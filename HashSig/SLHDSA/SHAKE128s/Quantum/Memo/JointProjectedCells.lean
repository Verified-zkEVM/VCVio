/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedRows
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.MessageEligible
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointFramedIncidence

/-!
# Row-weighted Kraus charge of the projected reference, split by message cells

The row-weighted averaged Kraus charge of the projected reference against a stock reference
(`sum_projected_rankKrausWeight_average_le_rows`) is stated on three row classes of each public
key. This file
regroups that bound into two classes:

* the **separated message rows** (`separatedMessageRow`): at a publicly separated key, the rows
  whose address is a message cell (`messageCells`), the rows read by the FORS charge;
* all other rows.

The second class pays `averagedChargeCoefficient · ε` per unit of weight, and the first pays
`4 ε` only when the public root has a zero leading byte (`rootFrame`), with `ε = 2⁻¹ ^ 128`
(`sum_projected_rankKrausWeight_average_le_messageCells`). At a separated key the message cells
are exactly the message rows, and the structural and key rows lie outside them. At a key that is
not separated a structural row can be a message cell, so all of its rows take the larger charge.

The row masses are arrival weights of the unstopped projected reference: on the row weight of
direct calls (`directRowWeight`), the arrival weight of the history run is the row mass
`projectedRowMass` (`historyArrivalWeight_directRowWeight_eq`). A class and its complement carry at
most `q` for a program making at most `q` direct calls (`projectedRowMass_add_not_le`). Over
uniformly sampled graph cells the public root has a zero leading byte with probability `2⁻⁸`
(`sum_inv_card_mul_ite_rootFrame_le`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime RandomizerGate

/-! ## Public roots with a zero leading byte -/

open Classical in
/-- Over uniformly sampled graph cells, the public root has a zero leading byte with probability
at most `2⁻⁸`. -/
theorem sum_inv_card_mul_ite_rootFrame_le (seed : Digest) (padding : Padding) :
    ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
        (if rootFrame (⟨seed, seed, (c, padding)⟩ : Setup).pk then 1 else 0) ≤ (2 ^ 8)⁻¹ := by
  have h := sum_inv_card_mul_ite_rootFrame_mul_le seed padding 1 1 (fun _ => 1) fun _ => le_rfl
  simpa only [mul_one, one_div] using h

variable (D : Finset Bytes) {X : Type} (address : X → D)

/-! ## Separated message rows -/

/-- At query point `p`, the public key is publicly separated and the address is a message cell of
the key. -/
@[expose] def separatedMessageRow (pk : PublicKey) (p : X) : Prop :=
  ¬ HashSeparation.Possible (pk.seed, pk.root) ∧ address p ∈ messageCells D pk

/-- A message row of a publicly separated key is a separated message row. -/
theorem separatedMessageRow_of_messageRow {pk : PublicKey}
    (separated : ¬ HashSeparation.Possible (pk.seed, pk.root)) {p : X}
    (h : messageRow pk (fun p => (address p).1) p) : separatedMessageRow D address pk p :=
  ⟨separated, mem_messageCells.2 h.1⟩

/-- A structural row is not a separated message row. -/
theorem not_separatedMessageRow_of_structuralRow {pk : PublicKey} {p : X}
    (h : structuralRow pk (fun p => (address p).1) p) : ¬ separatedMessageRow D address pk p :=
  fun hm => ((messageRow_iff_of_separated hm.1 _ p).2 (mem_messageCells.1 hm.2)).2 h

/-- A key row is not a separated message row. -/
theorem not_separatedMessageRow_of_keyRow {pk : PublicKey} {p : X}
    (h : keyRow pk (fun p => (address p).1) p) : ¬ separatedMessageRow D address pk p :=
  fun hm => h.2 (mem_messageCells.1 hm.2)

variable [Fintype X] [DecidableEq X]

/-! ## Arrival weights on rows -/

/-- The arrival weight of the projected reference on the row weight of direct calls is its row
mass. -/
theorem historyArrivalWeight_directRowWeight_eq (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A)
    (row : X → Prop) [DecidablePred row] :
    historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (directRowWeight D row) x served
        (initial.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix =
      projectedRowMass D address setup memo I x served initial row := by
  classical
  let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
  have hw : directRowWeight D row =
      fun h i σ => if referenceDirect X i then directRowWeight D row h i σ else 0 := by
    funext h i σ
    cases i <;> rfl
  have additive : ∀ h i {ι : Type _} (g : ι → Matrix ((referenceSpec X).In i ×
      Database D DigestBits) ((referenceSpec X).In i × Database D DigestBits) ℂ),
      Summable g → (∀ b, (g b).PosSemidef) →
        directRowWeight D row h i (∑' b, g b) = ∑' b, directRowWeight D row h i (g b) := by
    intro h i ι g hg hpos
    cases i with
    | inl u => exact rowWeight_tsum _ hg hpos
    | inr request => exact (tsum_zero (α := ℝ≥0∞)).symm
  calc _ = historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
          (referenceLedger X) (SubState.basis Database.empty)
          (projectedSteps D address setup memo)
          (fun h i σ => if referenceDirect X i then directRowWeight D row h i σ else 0) x served
          start.matrix :=
        congrArg (fun wt => historyArrivalWeight (D := QReg.of (Database D DigestBits)) I
          (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
          (projectedSteps D address setup memo) wt x served start.matrix) hw
    _ = _ := (tsum_rankPrefix_branchWeight_eq (spec := referenceSpec X) (H := List HashOutput)
          (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h) (referenceLedger X)
          (SubState.basis Database.empty) (projectedSteps D address setup memo)
          (directRowWeight D row) (referenceDirect X) additive x served
          start.posSemidef).symm
    _ = _ := by
      unfold projectedRowMass
      refine tsum_congr fun n => ?_
      rw [DSubInstrument.branchWeight_eq_tsum]
      refine tsum_congr fun a => ?_
      change directRowWeight D row a.history a.port (callInput a.expose (Database D DigestBits)
        ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post start
          a).matrix) = _
      generalize (projectedPrefix D address I (referenceDirect X) setup memo x served n).post
        start a = ρ
      rcases a with ⟨h, B, i, E, e⟩
      cases i with
      | inl u =>
        cases u
        rw [pointArrivalMass_direct]
        exact (rowWeight_callInput (J := X × DigestBits) e _ ρ.matrix).trans
          ((rowWeight_eq_sum _ _).trans
            (congrArg ENNReal.ofReal (Finset.sum_congr rfl fun b _ => by congr)))
      | inr request =>
        rw [pointArrivalMass_inr, ENNReal.ofReal_zero]
        rfl

/-! ## Row masses of disjoint and nested classes -/

section rows

variable {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}

/-- The point arrival masses of two disjoint row classes add up to that of their union. -/
theorem pointArrivalMass_add_of_disjoint {D' : Type*} [Fintype D'] {row row' : X → Prop}
    (disjoint : ∀ p, row p → ¬ row' p) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D')) :
    pointArrivalMass (fun _ => row) a ρ + pointArrivalMass (fun _ => row') a ρ =
      pointArrivalMass (fun _ p => row p ∨ row' p) a ρ := by
  classical
  unfold pointArrivalMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hr : row p
  · simp [hr, disjoint p hr]
  · by_cases hr' : row' p <;> simp [hr, hr']

/-- The point arrival mass is monotone in the row class. -/
theorem pointArrivalMass_mono {D' : Type*} [Fintype D'] {row row' : X → Prop}
    (h : ∀ p, row p → row' p) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D')) :
    pointArrivalMass (fun _ => row) a ρ ≤ pointArrivalMass (fun _ => row') a ρ := by
  classical
  unfold pointArrivalMass
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hr : row p
  · simp [hr, h p hr]
  · simp only [hr, ite_false]
    split_ifs
    · exact arrivalWeight_nonneg a ρ p
    · exact le_rfl

/-- The row masses of two disjoint row classes add up to that of their union. -/
theorem projectedRowMass_add_of_disjoint (setup : Setup) (memo : Bytes → Digest)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A)
    {row row' : X → Prop} (disjoint : ∀ p, row p → ¬ row' p) :
    projectedRowMass D address setup memo I x served initial row +
        projectedRowMass D address setup memo I x served initial row' =
      projectedRowMass D address setup memo I x served initial (fun p => row p ∨ row' p) := by
  unfold projectedRowMass
  rw [← tsum_add]
  refine tsum_congr fun n => ?_
  rw [← tsum_add]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.ofReal_add (pointArrivalMass_nonneg _ a _) (pointArrivalMass_nonneg _ a _),
    pointArrivalMass_add_of_disjoint disjoint]

/-- The row mass is monotone in the row class. -/
theorem projectedRowMass_mono (setup : Setup) (memo : Bytes → Digest)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A)
    {row row' : X → Prop} (h : ∀ p, row p → row' p) :
    projectedRowMass D address setup memo I x served initial row ≤
      projectedRowMass D address setup memo I x served initial row' :=
  tsum_le_tsum fun _ => tsum_le_tsum fun a =>
    ENNReal.ofReal_le_ofReal (pointArrivalMass_mono h a _)

/-- For a program making at most `q` direct calls, a row class and its complement carry at most
`q`. -/
theorem projectedRowMass_add_not_le (setup : Setup) (memo : Bytes → Digest)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A)
    {q : ℕ} (bound : x.IsQueryBoundAt (.inl ()) q) (row : X → Prop) :
    projectedRowMass D address setup memo I x served initial row +
        projectedRowMass D address setup memo I x served initial (fun p => ¬ row p) ≤ q := by
  let address' : X → Bytes := fun p => (address p).1
  let pk := setup.pk
  let rows := projectedRowMass D address setup memo I x served initial
  calc rows row + rows (fun p => ¬ row p) = rows (fun p => row p ∨ ¬ row p) :=
        projectedRowMass_add_of_disjoint D address I setup memo x served initial
          fun _ h h' => h' h
    _ ≤ rows (fun p => (structuralRow pk address' p ∨ keyRow pk address' p) ∨
          messageRow pk address' p) :=
        projectedRowMass_mono D address I setup memo x served initial fun p _ =>
          (structuralRow_or_keyRow_or_messageRow pk address' p).elim (fun h => .inl (.inl h))
            fun h => h.elim (fun h => .inl (.inr h)) .inr
    _ = rows (fun p => structuralRow pk address' p ∨ keyRow pk address' p) +
          rows (messageRow pk address') :=
        (projectedRowMass_add_of_disjoint D address I setup memo x served initial
          fun _ h hm => h.elim (fun hs => not_messageRow_of_structuralRow hs hm)
            fun hk => not_keyRow_of_messageRow hm hk).symm
    _ = rows (structuralRow pk address') + rows (keyRow pk address') +
          rows (messageRow pk address') :=
        congrArg (· + rows (messageRow pk address'))
          (projectedRowMass_add_of_disjoint D address I setup memo x served initial
            fun _ => not_keyRow_of_structuralRow).symm
    _ ≤ q := projectedRowMass_add_add_le D address setup memo pk I x served initial bound

end rows

/-! ## Regrouping the class charges -/

/-- The key-row charge `4 ε` is at most the structural-row charge
`averagedChargeCoefficient · ε`, with `ε = 2⁻¹ ^ 128`. -/
private theorem four_div_le_rowCharge :
    4 / 2 ^ 128 ≤ averagedChargeCoefficient / 2 ^ 128 :=
  div_le_div_of_nonneg_right (by linarith [six_le_averagedChargeCoefficient]) (by positivity)

open Classical in
/-- **Charges by row class, regrouped by separated message rows.** The class charges of
`sum_projected_rankKrausWeight_average_le_rows` at one setup are at most
`averagedChargeCoefficient · ε` times the row mass off the separated message rows plus `4 ε`
times the row mass of the separated message rows when the public root has a zero leading byte. -/
theorem projectedRowMass_classes_le_separatedMessageRow (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A) :
    let address' : X → Bytes := fun p => (address p).1
    let rows := projectedRowMass D address setup memo I x served initial
    ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) * rows (structuralRow setup.pk address') +
        ENNReal.ofReal (4 / 2 ^ 128) * rows (keyRow setup.pk address') +
        (if rootFrame setup.pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
          rows (messageRow setup.pk address') ≤
      ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
          rows (fun p => ¬ separatedMessageRow D address setup.pk p) +
        (if rootFrame setup.pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
          rows (separatedMessageRow D address setup.pk) := by
  intro address' rows
  set K := ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128)
  set f := if rootFrame setup.pk then ENNReal.ofReal (4 / 2 ^ 128) else 0
  have h4 : ENNReal.ofReal (4 / 2 ^ 128) ≤ K := ENNReal.ofReal_le_ofReal four_div_le_rowCharge
  have hf : f ≤ K := by
    simp only [f]
    split_ifs
    · exact h4
    · exact zero_le
  let pk := setup.pk
  let m := separatedMessageRow D address pk
  have hSK : rows (structuralRow pk address') + rows (keyRow pk address') ≤ rows fun p => ¬ m p :=
    (projectedRowMass_add_of_disjoint D address I setup memo x served initial
      fun _ => not_keyRow_of_structuralRow).trans_le
      (projectedRowMass_mono D address I setup memo x served initial fun _ h =>
        h.elim (not_separatedMessageRow_of_structuralRow D address)
          (not_separatedMessageRow_of_keyRow D address))
  have step : K * rows (structuralRow pk address') +
      ENNReal.ofReal (4 / 2 ^ 128) * rows (keyRow pk address') ≤
      K * (rows (structuralRow pk address') + rows (keyRow pk address')) := by
    rw [mul_add]
    gcongr
  by_cases separated : ¬ HashSeparation.Possible (pk.seed, pk.root)
  · refine add_le_add (step.trans (mul_le_mul_right hSK _))
      (mul_le_mul_right (projectedRowMass_mono D address I setup memo x served initial
        fun _ => separatedMessageRow_of_messageRow D address separated) _)
  · have hE : rows (messageRow pk address') ≤ rows fun p => ¬ m p ∧ ¬ structuralRow pk address' p ∧
        ¬ keyRow pk address' p :=
      projectedRowMass_mono D address I setup memo x served initial fun p h =>
        ⟨fun hm => separated hm.1, h.2, not_keyRow_of_messageRow h⟩
    calc _ ≤ K * (rows (structuralRow pk address') + rows (keyRow pk address')) +
          K * rows (messageRow pk address') :=
          add_le_add step (mul_le_mul_left hf _)
      _ ≤ K * ((rows (structuralRow pk address') + rows (keyRow pk address')) +
          rows fun p => ¬ m p ∧ ¬ structuralRow pk address' p ∧ ¬ keyRow pk address' p) :=
          (add_le_add le_rfl (mul_le_mul_right hE _)).trans_eq (mul_add _ _ _).symm
      _ ≤ K * rows fun p => ¬ m p := by
          refine mul_le_mul_right ?_ _
          rw [projectedRowMass_add_of_disjoint D address I setup memo x served initial
              fun _ => not_keyRow_of_structuralRow,
            projectedRowMass_add_of_disjoint D address I setup memo x served initial
              fun _ h h' => h.elim h'.2.1 h'.2.2]
          exact projectedRowMass_mono D address I setup memo x served initial fun _ h =>
            h.elim (fun h => h.elim (not_separatedMessageRow_of_structuralRow D address)
              (not_separatedMessageRow_of_keyRow D address)) fun h => h.1
      _ ≤ _ := le_self_add

/-! ## The averaged charge on separated message rows -/

open Classical in
/-- **Row-weighted averaged Kraus charge, split by separated message rows.** Under the hypotheses
of `sum_projected_rankKrausWeight_average_le_rows`, the maximum of the projection loss and
the total rank cost against the stock reference, averaged over eligible pairs, is bounded by

* `averagedChargeCoefficient · ε` times the row mass off the separated message rows, and
* `4 ε` times the row mass of the separated message rows, only when the public root has a zero
  leading byte (`rootFrame`),

with `ε = 2⁻¹ ^ 128`. The row masses are those of the unstopped projected reference; a class and
its complement carry at most `q` (`projectedRowMass_add_not_le`). -/
theorem average_max_rankCost_projectedLoss_le_messageCells (memo : Bytes → Digest)
    (seed : Digest) (padding : Padding)
    (stockOverlay : Digest → Setup → List HashOutput → X → Option DigestBits)
    (agree : ∀ key c h x, key ≠ seed →
      ¬ framedJointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        stockOverlay key ⟨seed, seed, (c, padding)⟩ h x =
          openTableBits D address ⟨seed, seed, (c, padding)⟩ h x)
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
    let rows := fun (c : Cells) (row : X → Prop) =>
      projectedRowMass D address (setup c) memo I (x (setup c).pk) served initial row
    (∑' ck, keyWeight ck * max
      (∑' n, rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (s₀ := projectedSteps D address (setup ck.1) memo)
        (fun h i r => projectedKraus D address (setup ck.1) memo h i r -
          stockKraus D address (setup ck.1) memo (stockOverlay ck.2 (setup ck.1) h) i r)
        (cut ck) served start.matrix n)
      (historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address (setup ck.1) memo) (projectedLoss D X (setup ck.1))
        (cut ck) served start.matrix)) ≤
      ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
            rows c (fun p => ¬ separatedMessageRow D address (setup c).pk p) +
          (if rootFrame (setup c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
            rows c (separatedMessageRow D address (setup c).pk)) := by
  intro setup keyWeight start cut rows
  refine (average_max_rankCost_projectedLoss_le_rows D address memo seed padding
    stockOverlay
    agree I x stop served initial q cap eligible good).trans ?_
  exact Finset.sum_le_sum fun c _ => mul_le_mul_right
    (projectedRowMass_classes_le_separatedMessageRow D address (setup c) memo I
      (x (setup c).pk) served initial) _

open Classical in
/-- Restrict the shared estimate to disagreement on the first `q` direct calls. -/
theorem sum_projected_rankKrausWeight_average_le_messageCells (memo : Bytes → Digest)
    (seed : Digest) (padding : Padding)
    (stockOverlay : Digest → Setup → List HashOutput → X → Option DigestBits)
    (agree : ∀ key c h x, key ≠ seed →
      ¬ framedJointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        stockOverlay key ⟨seed, seed, (c, padding)⟩ h x =
          openTableBits D address ⟨seed, seed, (c, padding)⟩ h x)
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
        (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
            rows c (fun p => ¬ separatedMessageRow D address (setup c).pk p) +
          (if rootFrame (setup c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
            rows c (separatedMessageRow D address (setup c).pk)) := by
  intro setup keyWeight start cut rows
  refine le_trans ?_ (average_max_rankCost_projectedLoss_le_messageCells D address memo seed padding
    stockOverlay
    agree I x stop served initial q cap eligible good)
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun ck => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right ((sum_le_tsum _).trans (le_max_left _ _)) _

end SLHDSA.SHAKE128s.CanonicalOverlay
