/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedTrace
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedStep

/-!
# Kraus charge of the projected reference

The projected reference (`projectedSteps`) is compared with a stock runtime over the same
compressed oracle (`stockKraus`): its direct call is the overlaid call with a stock table, and its
signing call is the same signing read. Fix one setup and stock tables that agree with the open
tables off a set of points depending on the ledger.

* **Per arrival.** The Kraus weight of the difference at an arrival is at most the weight of its
  call input outside the good projector plus four times its point arrival mass on that set
  (`arrivalKrausWeight_projected_le_of_agree`); a signing arrival costs nothing.
* **Per run.** On a publicly separated setup, the weights outside the good projector are paid out
  of the history potential `projectedPotential` along the run, started from the empty database
  (`tsum_rankKrausWeight_add_releaseWeight_le_directCharge`). The Kraus weights summed over all
  direct ranks, plus the release weights of the signing calls, are at most four times the point
  arrival masses on that set plus the direct charges of the call inputs, summed over the arrivals
  of all direct ranks, plus the release charges of the signing calls. The direct charge of a call
  input is the transition constant times its weight at parents with a target plus the release
  constant times its weight at unreleased parents (`directCharge_callInput_eq`). All terms are
  nonnegative, and the release weights and release charges stay on opposite sides: they are
  compared only on average over the released graph cells.

The bound holds for every program. The truncation at a query budget and the stopping of the run
come from the program it is applied to: a stopped program that makes at most `q` direct calls
has no arrival at a direct rank `n ≥ q`. Redrawing a coordinate left unavailable by a ledger
preserves the public separation test that the signing step needs (`possible_redraw_iff`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime AdaptiveFors

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-! ## Direct charges at arrivals -/

/-- The rows of a direct call at a parent with a target at the ledger. -/
abbrev targetPoint (setup : Setup) (served : List HashOutput) (x : X) : Prop :=
  (projectedTargets D setup served (address x)).isSome

/-- The rows of a direct call at a parent unreleased at the ledger. -/
abbrev unreleasedPoint (setup : Setup) (served : List HashOutput) (x : X) : Prop :=
  address x ∈ unreleasedRows D setup served

open Classical in
/-- At an arrival, the direct charge of the call input is the transition constant times the point
arrival mass at parents with a target plus the release constant times the point arrival mass at
unreleased parents. A signing arrival has neither. -/
theorem directCharge_callInput_eq (setup : Setup)
    (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × Database D DigestBits)) :
    directCharge D address setup a.history a.port
        (callInput a.expose (Database D DigestBits) ρ.matrix) =
      ENNReal.ofReal transitionConstant *
          ENNReal.ofReal (pointArrivalMass (targetPoint D address setup) a ρ) +
        ENNReal.ofReal releaseConstant *
          ENNReal.ofReal (pointArrivalMass (unreleasedPoint D address setup) a ρ) := by
  rcases a with ⟨h, B, i, E, e⟩
  cases i with
  | inl u =>
    cases u
    rw [pointArrivalMass_direct, pointArrivalMass_direct]
    refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) (congrArg (_ * ·) ?_) <;>
      refine (rowWeight_callInput (J := X × DigestBits) e _ ρ.matrix).trans
        ((rowWeight_eq_sum _ _).trans ?_) <;>
      exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun b _ => by congr)
  | inr request =>
    rw [pointArrivalMass_inr, pointArrivalMass_inr, ENNReal.ofReal_zero, mul_zero, mul_zero,
      add_zero]
    rfl

/-! ## The per-key charge -/

open Classical in
/-- **The charge of one arrival, off a point set.** If the stock tables agree with the open
tables off a set of points depending on the ledger, the Kraus weight of the difference between the
projected and the stock reference at an arrival is at most the weight of its call input outside
the good projector plus four times its point arrival mass on that set. A signing arrival has no
weight: both references read the signing digest in the same way. -/
theorem arrivalKrausWeight_projected_le_of_agree (setup : Setup) (memo : Bytes → Digest)
    (point : List HashOutput → X → Prop) (stock : List HashOutput → X → Option DigestBits)
    (agree : ∀ served x, ¬ point served x →
      stock served x = openTableBits D address setup served x)
    (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × Database D DigestBits)) :
    arrivalKrausWeight (D := QReg.of (Database D DigestBits)) (fun h i r =>
        projectedKraus D address setup memo h i r -
          stockKraus D address setup memo (stock h) i r) a ρ.matrix ≤
      potential (1 - goodProjector (projectedTargets D setup a.history))
          (callInput a.expose (Database D DigestBits) ρ.matrix) +
        4 * ENNReal.ofReal (pointArrivalMass point a ρ) := by
  rcases a with ⟨h, B, i, E, e⟩
  cases i with
  | inl u =>
    cases u
    rw [arrivalKrausWeight_eq]
    refine (krausWeight_projectedKraus_sub_stockKraus_le_of_agree D address setup memo h (stock h)
      (point h) (agree h) (posSemidef_callInput e ρ.posSemidef)).trans
      (add_le_add le_rfl (le_of_eq ?_))
    rw [pointArrivalMass_direct]
    exact congrArg (4 * ·) ((rowWeight_callInput (J := X × DigestBits) e _ ρ.matrix).trans
      (rowWeight_eq_sum _ _))
  | inr request =>
    have hzero : arrivalKrausWeight (D := QReg.of (Database D DigestBits)) (fun h i r =>
        projectedKraus D address setup memo h i r -
          stockKraus D address setup memo (stock h) i r) ⟨h, B, .inr request, E, e⟩ ρ.matrix =
        0 := by
      rw [arrivalKrausWeight_eq]
      refine tsum_eq_zero_iff.2 fun r => ?_
      change ENNReal.ofReal (MatrixMap.conj (signKraus D setup memo request r -
        signKraus D setup memo request r) _).trace.re = 0
      simp
    rw [hzero]
    exact zero_le

/-- The joint potential pays for the actual missing mass of direct steps and the
release weight of signing steps. Both charges are evaluated on the projected run.
The release weight stays on the left so it can be compared with the release
charge after averaging over hidden graph cells. -/
theorem projectedLoss_add_releaseWeight_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A) :
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let Db := Database D DigestBits
    let Weight := List HashOutput → ∀ i : (referenceSpec X).Port,
      Matrix ((referenceSpec X).In i × Db) ((referenceSpec X).In i × Db) ℂ → ℝ≥0∞
    let arrivals := fun wt : Weight => historyArrivalWeight (spec := referenceSpec X)
      (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address setup memo) wt x served start.matrix
    arrivals (projectedLoss D X setup) + arrivals (releaseWeight D X setup memo) ≤
      arrivals (directCharge D address setup) + arrivals (releaseCharge D X setup memo) := by
  intro start Db Weight arrivals
  have hstart : start.matrix.PosSemidef := start.posSemidef
  have telescope := historyArrivalWeight_le_potential (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo)
    (projectedPotential D setup) (fun _ _ _ _ _ => le_rfl)
    (fun h i σ => projectedLoss D X setup h i σ + releaseWeight D X setup memo h i σ)
    (fun h i σ => directCharge D address setup h i σ + releaseCharge D X setup memo h i σ)
    (fun h i σ hσ => by
      simp only [projectedSteps_kraus]
      cases i with
      | inl u =>
        cases u
        simp only [projectedLoss, referenceDirect_inl, referenceLedger_inl, ↓reduceIte,
          releaseWeight_inl, releaseCharge_inl, projectedKraus_inl, add_zero]
        change _ + ∑' _ : Unit, _ ≤ _
        rw [tsum_fintype, Fintype.sum_unique]
        exact potential_projectedDirectKraus_le D address setup h hσ
      | inr request =>
        simp only [projectedLoss, referenceDirect_inr, Bool.false_eq_true, ↓reduceIte, zero_add,
          projectedKraus_inr, directCharge_inr]
        exact releaseWeight_add_potential_signKraus_le D setup separated memo request h hσ)
    x served hstart
  rw [historyArrivalWeight_add, historyArrivalWeight_add,
    show potential (projectedPotential D setup served) start.matrix = 0 from
      potential_projectedPotential_kronecker_single_empty D setup served initial.matrix,
    zero_add] at telescope
  exact telescope

/-- The terminal mass of the projected reference pays for the initial trace up
to the direct and release charges. Retaining the release weight on the left
allows averaging over setups before estimating the survival probability. -/
theorem trace_add_releaseWeight_le_terminal_add_charges (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    {x : QuantumComp L (referenceSpec X) Z A} (hx : x.Lossless I)
    (served : List HashOutput) (initial : SubState A) :
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let Db := Database D DigestBits
    let Weight := List HashOutput → ∀ i : (referenceSpec X).Port,
      Matrix ((referenceSpec X).In i × Db) ((referenceSpec X).In i × Db) ℂ → ℝ≥0∞
    let arrivals := fun wt : Weight => historyArrivalWeight (spec := referenceSpec X)
      (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address setup memo) wt x served start.matrix
    let run := runWithRuntimeHistory (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address setup memo) x served
    ENNReal.ofReal initial.matrix.trace.re + arrivals (releaseWeight D X setup memo) ≤
      (∑' b, ENNReal.ofReal (run.branch b start.matrix).trace.re) +
        (arrivals (directCharge D address setup) + arrivals (releaseCharge D X setup memo)) := by
  intro start Db Weight arrivals run
  have balance := projectedLoss_add_terminal_trace D address setup memo I hx served
    start.posSemidef
  have eq : start.matrix.trace = initial.matrix.trace := by
    rw [SubState.matrix_prod, Matrix.trace_kronecker, SubState.trace_basis, mul_one]
  rw [eq, add_comm] at balance
  rw [← balance, add_assoc]
  exact add_le_add le_rfl (projectedLoss_add_releaseWeight_le D address setup separated memo
    I x served initial)

open Classical in
/-- **Row-resolved per-key charge of the projected reference.** Fix a publicly separated setup
and stock tables agreeing with the open tables off a set of points depending on the ledger. Run
any program from the empty database against the projected reference. Take the maximum of its
projection loss and its total Kraus disagreement with the stock reference. That maximum plus
the release weights of the signing calls is at most

* four times the point arrival mass on that set plus the direct charge of the call input
  (`directCharge`), summed over the arrivals of all direct ranks, plus
* the release charges of the signing calls.

The direct charge of a call input is `transitionConstant` times its weight on the rows at parents
with a target plus `releaseConstant` times its weight on the rows at unreleased parents
(`directCharge_callInput_eq`). The bound holds for every program `x`; the truncation at a query
budget and the stopping of the run come from instantiating `x` with a stopped program. -/
theorem max_rankCost_projectedLoss_add_releaseWeight_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (point : List HashOutput → X → Prop)
    (stock : List HashOutput → X → Option DigestBits)
    (agree : ∀ served x, ¬ point served x →
      stock served x = openTableBits D address setup served x)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A) :
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let run := fun n => projectedPrefix D address I (referenceDirect X) setup memo x served n
    max (∑' n, rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (s₀ := projectedSteps D address setup memo)
        (fun h i r => projectedKraus D address setup memo h i r -
          stockKraus D address setup memo (stock h) i r) x served start.matrix n)
      (historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (projectedLoss D X setup) x served start.matrix) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseWeight D X setup memo) x served
        start.matrix ≤
    (∑' n, ∑' a, (4 * ENNReal.ofReal (pointArrivalMass point a ((run n).post start a)) +
      directCharge D address setup a.history a.port
        (callInput a.expose (Database D DigestBits) ((run n).post start a).matrix))) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseCharge D X setup memo) x served
        start.matrix := by
  intro start run
  have hstart : start.matrix.PosSemidef := start.posSemidef
  let Db := Database D DigestBits
  let Weight := List HashOutput → ∀ i : (referenceSpec X).Port,
    Matrix ((referenceSpec X).In i × Db) ((referenceSpec X).In i × Db) ℂ → ℝ≥0∞
  let arrivals := fun wt : Weight => historyArrivalWeight (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo) wt x served start.matrix
  let direct := fun wt : Weight => fun h (i : (referenceSpec X).Port) σ =>
    if referenceDirect X i then wt h i σ else 0
  have ranks (wt : Weight)
      (additive : ∀ h i {ι : Type _} (g : ι → Matrix ((referenceSpec X).In i × Db)
        ((referenceSpec X).In i × Db) ℂ), Summable g → (∀ b, (g b).PosSemidef) →
          wt h i (∑' b, g b) = ∑' b, wt h i (g b)) :
      ∑' n, ∑' a, wt a.history a.port (callInput a.expose Db ((run n).post start a).matrix) =
        arrivals (direct wt) := by
    refine Eq.trans ?_ (tsum_rankPrefix_branchWeight_eq (spec := referenceSpec X)
      (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address setup memo) wt (referenceDirect X)
      additive x served hstart)
    refine tsum_congr fun n => ?_
    rw [DSubInstrument.branchWeight_eq_tsum]
    rfl
  let outside : Weight := fun h _ σ => potential (1 - goodProjector (projectedTargets D setup h)) σ
  let joint := ∑' n, ∑' a, 4 * ENNReal.ofReal (pointArrivalMass point a ((run n).post start a))
  have kraus : (∑' n, rankKrausWeight (D := QReg.of Db) I (referenceDirect X) (fun _ _ h => h)
      (referenceLedger X) (SubState.basis Database.empty)
      (s₀ := projectedSteps D address setup memo)
      (fun h i r => projectedKraus D address setup memo h i r -
        stockKraus D address setup memo (stock h) i r) x served start.matrix n) ≤
      arrivals (direct outside) + joint := by
    rw [← ranks outside fun h i _ g hg hpos => potential_tsum _ hg hpos, ← tsum_add]
    refine tsum_le_tsum fun n => ?_
    rw [rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum, ← tsum_add]
    exact tsum_le_tsum fun a => arrivalKrausWeight_projected_le_of_agree D address setup memo
      point stock agree a ((run n).post start a)
  have telescope := projectedLoss_add_releaseWeight_le D address setup separated memo I x
    served initial
  have charge : arrivals (directCharge D address setup) =
      ∑' n, ∑' a, directCharge D address setup a.history a.port
        (callInput a.expose Db ((run n).post start a).matrix) := by
    rw [ranks (directCharge D address setup) fun h i _ g hg hpos => ?_]
    · refine congrArg arrivals (funext fun h => funext fun i => funext fun σ => ?_)
      cases i with
      | inl u => simp [direct]
      | inr request => simp [direct, directCharge_inr]
    · cases i with
      | inl u =>
        cases u
        refine (congrArg₂ (· + ·) (congrArg (_ * ·) (rowWeight_tsum _ hg hpos))
          (congrArg (_ * ·) (rowWeight_tsum _ hg hpos))).trans ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        rfl
      | inr request => exact (tsum_zero (α := ℝ≥0∞)).symm
  calc _ ≤ arrivals (direct outside) + joint + arrivals (releaseWeight D X setup memo) :=
        add_le_add (max_le kraus (show arrivals (direct outside) ≤ _ from le_self_add)) le_rfl
    _ = (arrivals (direct outside) + arrivals (releaseWeight D X setup memo)) + joint := by ring
    _ ≤ (arrivals (directCharge D address setup) + arrivals (releaseCharge D X setup memo)) +
        joint := add_le_add telescope le_rfl
    _ = _ := by
        have hsplit : (∑' n, ∑' a, (4 * ENNReal.ofReal
              (pointArrivalMass point a ((run n).post start a)) +
            directCharge D address setup a.history a.port
              (callInput a.expose Db ((run n).post start a).matrix))) =
            joint + ∑' n, ∑' a, directCharge D address setup a.history a.port
              (callInput a.expose Db ((run n).post start a).matrix) := by
          rw [← tsum_add]
          exact tsum_congr fun n => tsum_add
        rw [hsplit, charge]
        ring

open Classical in
/-- The direct rank cost alone satisfies the same charge bound. -/
theorem tsum_rankKrausWeight_add_releaseWeight_le_directCharge (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (point : List HashOutput → X → Prop)
    (stock : List HashOutput → X → Option DigestBits)
    (agree : ∀ served x, ¬ point served x →
      stock served x = openTableBits D address setup served x)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A) :
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let run := fun n => projectedPrefix D address I (referenceDirect X) setup memo x served n
    (∑' n, rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (s₀ := projectedSteps D address setup memo)
        (fun h i r => projectedKraus D address setup memo h i r -
          stockKraus D address setup memo (stock h) i r) x served start.matrix n) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseWeight D X setup memo) x served
        start.matrix ≤
    (∑' n, ∑' a, (4 * ENNReal.ofReal (pointArrivalMass point a ((run n).post start a)) +
      directCharge D address setup a.history a.port
        (callInput a.expose (Database D DigestBits) ((run n).post start a).matrix))) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseCharge D X setup memo) x served
        start.matrix := by
  exact le_trans (add_le_add (le_max_left _ _) le_rfl)
    (max_rankCost_projectedLoss_add_releaseWeight_le D address setup separated memo point stock
      agree I x served initial)

end SLHDSA.SHAKE128s.CanonicalOverlay
