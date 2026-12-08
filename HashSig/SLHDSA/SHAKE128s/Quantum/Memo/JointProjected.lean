/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedStep

/-!
# Per-key Kraus charge of the projected reference

The projected reference (`projectedSteps`) is compared with a stock runtime over the same
compressed oracle (`stockKraus`): its direct call is the overlaid call with a stock table, and its
signing call is the same signing read. Fix one setup and one memo slice key, with stock tables
that agree with the open tables off the joint points of that key.

* **Per arrival.** The Kraus weight of the difference at an arrival is at most the weight of its
  call input outside the good projector plus four times its joint arrival mass
  (`arrivalKrausWeight_projected_le`); a signing arrival costs nothing.
* **Per key.** On a publicly separated setup, the weights outside the good projector are paid out
  of the history potential `projectedPotential` along the run, started from the empty database
  (`tsum_rankKrausWeight_add_releaseWeight_le`). The Kraus weights summed over all direct ranks,
  plus the release weights of the signing calls, are at most four times the joint arrival masses
  plus `transitionConstant` times the traces, summed over the arrivals of all direct ranks, plus
  the release charges of the signing calls. All terms are nonnegative, and the release weights and
  release charges stay on opposite sides: they are compared only on average over the released
  graph cells.
* **Row-resolved.** For stock tables agreeing with the open tables off any history-dependent set
  of points, the Kraus weights plus the release weights are at most four times the point arrival
  masses on that set plus the direct charges of the call inputs, plus the release charges
  (`tsum_rankKrausWeight_add_releaseWeight_le_directCharge`). The direct charge of a call input
  is the transition constant times its weight at parents with a target plus the release constant
  times its weight at unreleased parents (`directCharge_callInput_eq`), and at most the transition
  constant times its trace (`directCharge_callInput_le`).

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

/-- At an arrival, the direct charge of the call input is at most the transition constant times
its trace. -/
theorem directCharge_callInput_le (setup : Setup)
    (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × Database D DigestBits)) :
    directCharge D address setup a.history a.port
        (callInput a.expose (Database D DigestBits) ρ.matrix) ≤
      ENNReal.ofReal transitionConstant * ENNReal.ofReal ρ.matrix.trace.re := by
  rcases a with ⟨h, B, i, E, e⟩
  cases i with
  | inl u =>
    cases u
    refine (directCharge_inl_le D address setup h (posSemidef_callInput e ρ.posSemidef)).trans_eq
      ?_
    exact congrArg (fun t : ℂ => ENNReal.ofReal transitionConstant * ENNReal.ofReal t.re)
      (trace_callInput e ρ.matrix)
  | inr request => exact (le_of_eq rfl).trans zero_le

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
      stock served x = openOverlay D address setup served x)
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

open Classical in
/-- **The charge of one arrival.** If the stock tables agree with the open tables off the joint
points, the Kraus weight of the difference between the projected and the stock reference at an
arrival is at most the weight of its call input outside the good projector plus four times its
joint arrival mass. A signing arrival has no weight: both references read the signing digest in the
same way. -/
theorem arrivalKrausWeight_projected_le (setup : Setup) (memo : Bytes → Digest) (key : Digest)
    (stock : List HashOutput → X → Option DigestBits)
    (agree : ∀ served x, ¬ jointPoint setup (fun x => (address x).1) key served x →
      stock served x = openOverlay D address setup served x)
    (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × Database D DigestBits)) :
    arrivalKrausWeight (D := QReg.of (Database D DigestBits)) (fun h i r =>
        projectedKraus D address setup memo h i r -
          stockKraus D address setup memo (stock h) i r) a ρ.matrix ≤
      potential (1 - goodProjector (projectedTargets D setup a.history))
          (callInput a.expose (Database D DigestBits) ρ.matrix) +
        4 * ENNReal.ofReal (jointArrivalMass setup (fun x => (address x).1) key a ρ) := by
  rw [jointArrivalMass_eq_pointArrivalMass]
  exact arrivalKrausWeight_projected_le_of_agree D address setup memo _ stock agree a ρ

open Classical in
/-- **Row-resolved per-key charge of the projected reference.** Fix a publicly separated setup
and stock tables agreeing with the open tables off a set of points depending on the ledger. Run
any program from the empty database against the projected reference. Then the Kraus weights of the
difference with the stock reference, summed over all direct ranks, plus the release weights of the
signing calls, are at most

* four times the point arrival mass on that set plus the direct charge of the call input
  (`directCharge`), summed over the arrivals of all direct ranks, plus
* the release charges of the signing calls.

The direct charge of a call input is `transitionConstant` times its weight on the rows at parents
with a target plus `releaseConstant` times its weight on the rows at unreleased parents
(`directCharge_callInput_eq`). The bound holds for every program `x`; the truncation at a query
budget and the stopping of the run come from instantiating `x` with a stopped program. -/
theorem tsum_rankKrausWeight_add_releaseWeight_le_directCharge (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (point : List HashOutput → X → Prop)
    (stock : List HashOutput → X → Option DigestBits)
    (agree : ∀ served x, ¬ point served x →
      stock served x = openOverlay D address setup served x)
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
  have telescope := historyArrivalWeight_le_potential (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo)
    (projectedPotential D setup) (fun _ _ _ _ _ => le_rfl)
    (fun h i σ => direct outside h i σ + releaseWeight D X setup memo h i σ)
    (fun h i σ => directCharge D address setup h i σ + releaseCharge D X setup memo h i σ)
    (fun h i σ hσ => by
      simp only [projectedSteps_kraus]
      cases i with
      | inl u =>
        cases u
        simp only [direct, referenceDirect_inl, referenceLedger_inl, ↓reduceIte, outside,
          releaseWeight_inl, releaseCharge_inl, projectedKraus_inl, add_zero]
        change _ + ∑' _ : Unit, _ ≤ _
        rw [tsum_fintype, Fintype.sum_unique]
        exact potential_projectedDirectKraus_le D address setup h hσ
      | inr request =>
        simp only [direct, referenceDirect_inr, Bool.false_eq_true, ↓reduceIte, zero_add,
          projectedKraus_inr, directCharge_inr]
        exact releaseWeight_add_potential_signKraus_le D setup separated memo request h hσ)
    x served hstart
  rw [historyArrivalWeight_add, historyArrivalWeight_add,
    show potential (projectedPotential D setup served) start.matrix = 0 from
      potential_projectedPotential_kronecker_single_empty D setup served initial.matrix,
    zero_add] at telescope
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
        add_le_add kraus le_rfl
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
/-- **Per-key charge of the projected reference.** Fix a publicly separated setup, a memo slice
key and stock tables agreeing with the open tables off the joint points of that key. Run any
program from the empty database against the projected reference. Then the Kraus weights of the
difference with the stock reference, summed over all direct ranks, plus the release weights of the
signing calls, are at most

* four times the joint arrival mass and the transition constant times the trace, summed over the
  arrivals of all direct ranks, plus
* the release charges of the signing calls.

Every term is nonnegative, and the release terms are kept on both sides: their difference cancels
only on average over the released graph cells. The bound holds for every program `x`; the
truncation at a query budget and the stopping of the run come from instantiating `x` with a
stopped program that makes a bounded number of direct calls. -/
theorem tsum_rankKrausWeight_add_releaseWeight_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (key : Digest) (stock : List HashOutput → X → Option DigestBits)
    (agree : ∀ served x, ¬ jointPoint setup (fun x => (address x).1) key served x →
      stock served x = openOverlay D address setup served x)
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
    (∑' n, ∑' a, (4 * ENNReal.ofReal
        (jointArrivalMass setup (fun x => (address x).1) key a ((run n).post start a)) +
      ENNReal.ofReal transitionConstant * ENNReal.ofReal ((run n).post start a).matrix.trace.re)) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseCharge D X setup memo) x served
        start.matrix := by
  intro start run
  refine (tsum_rankKrausWeight_add_releaseWeight_le_directCharge D address setup separated memo
    (jointPoint setup (fun x => (address x).1) key) stock agree I x served initial).trans
    (add_le_add (tsum_le_tsum fun n => tsum_le_tsum fun a => ?_) le_rfl)
  rw [jointArrivalMass_eq_pointArrivalMass]
  exact add_le_add le_rfl (directCharge_callInput_le D address setup a _)

end SLHDSA.SHAKE128s.CanonicalOverlay
