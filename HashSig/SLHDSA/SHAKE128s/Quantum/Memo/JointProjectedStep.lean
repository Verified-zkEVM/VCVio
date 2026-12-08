/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedReference
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointPoint
public import VCVio.Quantum.Foundations.ProjectedDisagreement

/-!
# Steps of the projected reference against its history potential

The projected reference (`projectedSteps`) pays the weight that its direct calls move outside the
good projector out of the history potential `Ψ_h = (1 - G_h) + λ Occ_h` (`projectedPotential`).
Here `G_h` is the good projector of the targets at the ledger `h`, `Occ_h` the occupancy of the
rows at unreleased parents and `λ = releaseConstant`. The potential vanishes on the empty
database (`potential_projectedPotential_kronecker_single_empty`).

* **Direct step.** The projection followed by the open-overlay call moves weight out of the good
  subspace only on rows at available parents, and records cells only on the queried rows. A direct
  call is charged `transitionConstant` times its weight on rows at available parents plus `λ`
  times its weight on rows at unreleased parents (`potential_projectedDirectKraus_le`,
  `directCharge`), which is at most `transitionConstant` times its trace (`directCharge_inl_le`).
* **Signing step.** On a publicly separated setup the signing read touches neither a target nor an
  unreleased row, and each output moves the rows it releases (`releasedRows`) from the occupancy
  to the targets (`releasedTargets`). The call pays a release weight, `λ` times the occupancy of
  those rows on each output (`releaseWeight`), and is charged the weight of each output outside
  the good projector of the released targets (`releaseCharge`)
  (`releaseWeight_add_potential_signKraus_le`). `releaseWeight_inr_eq_sum` and
  `releaseCharge_inr_eq_sum` write both as sums over the digest branches of the signing read.

`stockKraus` gives the Kraus operators of a stock runtime over the same compressed oracle, and
`krausWeight_projectedKraus_sub_stockKraus_le` bounds the difference at a direct call by the
weight outside the good projector plus four times the weight on the joint points; for stock tables
agreeing with the open table off any set of points, four times the weight on that set
(`krausWeight_projectedKraus_sub_stockKraus_le_of_agree`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime AdaptiveFors

/-! ## Released rows -/

variable (D : Finset Bytes)

/-- The rows released between two ledgers: base inputs parsed at a parent unavailable at the
first ledger and available at the second. -/
@[expose]
noncomputable def releasedRows (setup : Setup) (served served' : List HashOutput) : Finset D :=
  unreleasedRows D setup served \ unreleasedRows D setup served'

/-- The targets that the second ledger gives to the rows released since the first. -/
@[expose]
noncomputable def releasedTargets (setup : Setup) (served served' : List HashOutput) :
    D → Option (Finset DigestBits) :=
  fun x => if x ∈ releasedRows D setup served served' then projectedTargets D setup served' x
    else none

/-- A row without a target at a ledger that has one at a larger ledger has been released. -/
theorem mem_releasedRows_of_projectedTargets (setup : Setup) {served served' : List HashOutput}
    {x : D} (hnone : projectedTargets D setup served x = none) {t : Finset DigestBits}
    (hsome : projectedTargets D setup served' x = some t) :
    x ∈ releasedRows D setup served served' := by
  classical
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hsome
  obtain ⟨parsed, hparse, havail, -⟩ :=
    (availableParentTarget_eq_some_iff setup served' _ p).1 hp
  simp only [releasedRows, unreleasedRows, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, not_exists, not_and, not_not]
  refine ⟨⟨parsed, hparse, fun h => ?_⟩, fun parsed' hparse' => ?_⟩
  · have ht := (availableParentTarget_eq_some_iff setup served _ _).2 ⟨parsed, hparse, h, rfl⟩
    simp [projectedTargets, ht] at hnone
  · rw [hparse] at hparse'
    cases hparse'
    exact havail

private theorem goodCell_releasedTargets (setup : Setup) (served served' : List HashOutput)
    (x : D) :
    goodCell (projectedTargets D setup served x) = 1 ∨
      goodCell (releasedTargets D setup served served' x) = 1 := by
  by_cases hx : x ∈ releasedRows D setup served served'
  · left
    rw [projectedTargets_eq_none_of_mem_unreleasedRows D setup served
      (Finset.mem_sdiff.1 hx).1, goodCell_none]
  · right
    rw [releasedTargets, ite_eq_right hx, goodCell_none]

/-- The good projectors of the targets at a ledger and of the targets released after it
commute. -/
theorem commute_goodProjector_releasedTargets (setup : Setup) (served served' : List HashOutput) :
    Commute (goodProjector (projectedTargets D setup served))
      (goodProjector (releasedTargets D setup served served')) := by
  rw [Commute, SemiconjBy, goodProjector, goodProjector, piKron_mul, piKron_mul]
  refine congrArg piKron (funext fun x => ?_)
  rcases goodCell_releasedTargets D setup served served' x with h | h <;> simp [h]

/-- Along a growing ledger, the good projector factors into that of the earlier targets and that
of the released targets. -/
theorem goodProjector_projectedTargets_eq_mul (setup : Setup) {served served' : List HashOutput}
    (hsub : ∀ d ∈ served, d ∈ served') :
    goodProjector (projectedTargets D setup served') =
      goodProjector (projectedTargets D setup served) *
        goodProjector (releasedTargets D setup served served') := by
  rw [goodProjector, goodProjector, goodProjector, piKron_mul]
  refine congrArg piKron (funext fun x => ?_)
  by_cases hx : x ∈ releasedRows D setup served served'
  · rw [projectedTargets_eq_none_of_mem_unreleasedRows D setup served
      (Finset.mem_sdiff.1 hx).1, goodCell_none, Matrix.one_mul, releasedTargets, ite_eq_left hx]
  · rw [releasedTargets, ite_eq_right hx, goodCell_none, Matrix.mul_one]
    cases ht : projectedTargets D setup served x with
    | some t => rw [projectedTargets_mono D setup hsub x t ht]
    | none =>
      cases ht' : projectedTargets D setup served' x with
      | none => rfl
      | some t' => exact absurd (mem_releasedRows_of_projectedTargets D setup ht ht') hx

/-- Along a growing ledger, the occupancy of the unreleased rows splits into the occupancy of the
rows still unreleased and of the rows released. -/
theorem potential_occupancyFactor_unreleasedRows (setup : Setup)
    {served served' : List HashOutput} (hsub : ∀ d ∈ served, d ∈ served') {A : Type}
    [Fintype A] {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (hρ : ρ.PosSemidef) :
    potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served)) ρ =
      potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served')) ρ +
        potential (occupancyFactor (Y := DigestBits) (releasedRows D setup served served')) ρ := by
  rw [releasedRows, ← potential_occupancyFactor_union Finset.disjoint_sdiff hρ,
    Finset.union_sdiff_of_subset (unreleasedRows_subset D setup hsub)]

/-! ## The history potential -/

/-- The transition constant `(√2 + 2 √ε)² ε / (1 - ε)` of one query at the target density
`ε = 2⁻¹ ^ 128`. -/
@[expose]
noncomputable def transitionConstant : ℝ :=
  (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 * (2 : ℝ)⁻¹ ^ 128 / (1 - (2 : ℝ)⁻¹ ^ 128)

/-- The release constant `ε / (1 - ε)` at the target density `ε = 2⁻¹ ^ 128`: the price of one
recorded cell when its row is released. -/
@[expose]
noncomputable def releaseConstant : ℝ := (2 : ℝ)⁻¹ ^ 128 / (1 - (2 : ℝ)⁻¹ ^ 128)

private theorem two_inv_pow_lt_one : (2 : ℝ)⁻¹ ^ 128 < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)

/-- The release constant is nonnegative. -/
theorem releaseConstant_nonneg : 0 ≤ releaseConstant :=
  div_nonneg (by positivity) (sub_nonneg.2 two_inv_pow_lt_one.le)

/-- The transition constant is nonnegative. -/
theorem transitionConstant_nonneg : 0 ≤ transitionConstant :=
  div_nonneg (by positivity) (sub_nonneg.2 two_inv_pow_lt_one.le)

/-- The release constant is at most the transition constant. -/
theorem releaseConstant_le_transitionConstant : releaseConstant ≤ transitionConstant := by
  have hden : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ 128 := sub_nonneg.2 two_inv_pow_lt_one.le
  have hone : 1 ≤ (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 := by
    have : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith [Real.sqrt_nonneg ((2 : ℝ)⁻¹ ^ 128)]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hone) hden

/-- The history potential `Ψ_h = (1 - G_h) + λ Occ_h` of the projected reference, as the stacked
operator `[1 - G_h; √λ Occ_h]`: the weight outside the good projector of the targets at the ledger,
plus `releaseConstant` times the occupancy of the unreleased rows. -/
@[expose]
noncomputable def projectedPotential (setup : Setup) (served : List HashOutput) :
    Matrix (Database D DigestBits ⊕ Database D DigestBits) (Database D DigestBits) ℂ :=
  Matrix.fromRows (1 - goodProjector (projectedTargets D setup served))
    (((√releaseConstant : ℝ) : ℂ) • occupancyFactor (unreleasedRows D setup served))

/-- The history potential adds the weight outside the good projector and the scaled occupancy. -/
theorem potential_projectedPotential (setup : Setup) (served : List HashOutput) {A : Type}
    [Fintype A]
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ} (hρ : ρ.PosSemidef) :
    potential (projectedPotential D setup served) ρ =
      potential (1 - goodProjector (projectedTargets D setup served)) ρ +
        ENNReal.ofReal releaseConstant *
          potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served)) ρ := by
  classical
  rw [projectedPotential, potential_fromRows _ _ hρ,
    potential_sqrt_smul _ releaseConstant_nonneg]

/-- The history potential vanishes on the empty database. -/
theorem potential_projectedPotential_kronecker_single_empty (setup : Setup)
    (served : List HashOutput) {A : Type} [Fintype A] (ρ : Matrix A A ℂ) :
    potential (projectedPotential D setup served)
      (ρ ⊗ₖ Matrix.single (Database.empty : Database D DigestBits) Database.empty 1) = 0 := by
  classical
  rw [potential_kronecker_single_eq_zero]
  rw [projectedPotential, fromRows_mul, Matrix.sub_mul, Matrix.one_mul,
    goodProjector_mul_single_empty, sub_self, Matrix.smul_mul,
    occupancyFactor_mul_single_empty, smul_zero, fromRows_zero]

/-- Along a growing ledger, the weight outside the good projector grows by at most the weight
outside the good projector of the released targets. -/
theorem potential_one_sub_goodProjector_le_add (setup : Setup) {served served' : List HashOutput}
    (hsub : ∀ d ∈ served, d ∈ served') {A : Type} [Fintype A]
    {τ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ} (hτ : τ.PosSemidef) :
    potential (1 - goodProjector (projectedTargets D setup served')) τ ≤
      potential (1 - goodProjector (projectedTargets D setup served)) τ +
        potential (1 - goodProjector (releasedTargets D setup served served')) τ := by
  classical
  have hA := isStarProjection_one_kronecker_goodProjector (A := A) (projectedTargets D setup served)
  have hB := isStarProjection_one_kronecker_goodProjector (A := A)
    (releasedTargets D setup served served')
  have hAB : Commute ((1 : Matrix A A ℂ) ⊗ₖ goodProjector (projectedTargets D setup served))
      ((1 : Matrix A A ℂ) ⊗ₖ goodProjector (releasedTargets D setup served served')) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
      (commute_goodProjector_releasedTargets D setup served served').eq]
  rw [potential_one_sub_eq (isStarProjection_goodProjector _),
    potential_one_sub_eq (isStarProjection_goodProjector _),
    potential_one_sub_eq (isStarProjection_goodProjector _),
    ← ENNReal.ofReal_add (MatrixMap.re_trace_mul_nonneg hA.one_sub hτ)
      (MatrixMap.re_trace_mul_nonneg hB.one_sub hτ),
    goodProjector_projectedTargets_eq_mul D setup hsub, ← Matrix.one_mul (1 : Matrix A A ℂ),
    mul_kronecker_mul, Matrix.one_mul]
  exact ENNReal.ofReal_le_ofReal (MatrixMap.re_trace_mul_one_sub_mul_le hA hB hAB hτ)

/-! ## Charges of the calls -/

variable {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-- The Kraus operators of a stock runtime over the compressed oracle: the overlaid call with the
table `stock` at a direct call, and the signing read at a signing call. -/
@[expose]
noncomputable def stockKraus (setup : Setup) (memo : Bytes → Digest)
    (stock : X → Option DigestBits) : (i : (referenceSpec X).Port) →
      (referenceSpec X).Result i → Matrix ((referenceSpec X).Out i × Database D DigestBits)
        ((referenceSpec X).In i × Database D DigestBits) ℂ
  | .inl _, _ => AdditiveOracle.overlayCompressedKraus address stock
  | .inr request, r => signKraus D setup memo request r

/-- The charge of a direct call: the transition constant times its weight on rows at available
parents, plus the release constant times its weight on rows at unreleased parents. A signing call
is not charged here. -/
@[expose]
noncomputable def directCharge (setup : Setup) : List HashOutput → (i : (referenceSpec X).Port) →
    Matrix ((referenceSpec X).In i × Database D DigestBits)
      ((referenceSpec X).In i × Database D DigestBits) ℂ → ℝ≥0∞
  | served, .inl _, σ =>
    ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
        (projectedTargets D setup served (address q.1)).isSome) σ +
      ENNReal.ofReal releaseConstant * rowWeight (fun q : X × DigestBits =>
        address q.1 ∈ unreleasedRows D setup served) σ
  | _, .inr _, _ => 0

variable (X) in
/-- The release weight of a signing call: the release constant times the occupancy, on each of its
outputs, of the rows released by that output. A direct call has no release weight. -/
@[expose]
noncomputable def releaseWeight (setup : Setup) (memo : Bytes → Digest) :
    List HashOutput → (i : (referenceSpec X).Port) →
      Matrix ((referenceSpec X).In i × Database D DigestBits)
        ((referenceSpec X).In i × Database D DigestBits) ℂ → ℝ≥0∞
  | _, .inl _, _ => 0
  | served, .inr request, σ => ∑' r, ENNReal.ofReal releaseConstant *
      potential (occupancyFactor (Y := DigestBits)
        (releasedRows D setup served (referenceLedger X (.inr request) r served)))
        (MatrixMap.conj (signKraus D setup memo request r) σ)

variable (X) in
/-- The release charge of a signing call: the weight, on each of its outputs, outside the good
projector of the targets released by that output. A direct call has no release charge. -/
@[expose]
noncomputable def releaseCharge (setup : Setup) (memo : Bytes → Digest) :
    List HashOutput → (i : (referenceSpec X).Port) →
      Matrix ((referenceSpec X).In i × Database D DigestBits)
        ((referenceSpec X).In i × Database D DigestBits) ℂ → ℝ≥0∞
  | _, .inl _, _ => 0
  | served, .inr request, σ => ∑' r,
      potential (1 - goodProjector
        (releasedTargets D setup served (referenceLedger X (.inr request) r served)))
        (MatrixMap.conj (signKraus D setup memo request r) σ)

@[simp]
theorem stockKraus_inl (setup : Setup) (memo : Bytes → Digest) (stock : X → Option DigestBits)
    (u : Unit) (r : (referenceSpec X).Result (.inl u)) :
    stockKraus D address setup memo stock (.inl u) r =
      AdditiveOracle.overlayCompressedKraus address stock :=
  rfl

@[simp]
theorem stockKraus_inr (setup : Setup) (memo : Bytes → Digest) (stock : X → Option DigestBits)
    (request : Message) (r : (referenceSpec X).Result (.inr request)) :
    stockKraus D address setup memo stock (.inr request) r = signKraus D setup memo request r :=
  rfl

@[simp]
theorem directCharge_inr (setup : Setup) (served : List HashOutput) (request : Message)
    (σ : Matrix ((referenceSpec X).In (.inr request) × Database D DigestBits)
      ((referenceSpec X).In (.inr request) × Database D DigestBits) ℂ) :
    directCharge D address setup served (.inr request) σ = 0 :=
  rfl

@[simp]
theorem releaseWeight_inl (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput)
    (u : Unit) (σ : Matrix ((referenceSpec X).In (.inl u) × Database D DigestBits)
      ((referenceSpec X).In (.inl u) × Database D DigestBits) ℂ) :
    releaseWeight D X setup memo served (.inl u) σ = 0 :=
  rfl

@[simp]
theorem releaseCharge_inl (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput)
    (u : Unit) (σ : Matrix ((referenceSpec X).In (.inl u) × Database D DigestBits)
      ((referenceSpec X).In (.inl u) × Database D DigestBits) ℂ) :
    releaseCharge D X setup memo served (.inl u) σ = 0 :=
  rfl

/-- The charge of a direct call is at most the transition constant times its trace: the rows at
available and at unreleased parents are disjoint. -/
theorem directCharge_inl_le (setup : Setup) (served : List HashOutput)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    directCharge D address setup served (.inl ()) σ ≤
      ENNReal.ofReal transitionConstant * ENNReal.ofReal σ.trace.re := by
  have hdiag (j : (X × DigestBits) × Database D DigestBits) : 0 ≤ (σ j j).re :=
    (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := j))).1
  have hsum : rowWeight (fun q : X × DigestBits =>
        (projectedTargets D setup served (address q.1)).isSome) σ +
      rowWeight (fun q : X × DigestBits => address q.1 ∈ unreleasedRows D setup served) σ ≤
      ENNReal.ofReal σ.trace.re := by
    rw [rowWeight_eq_sum, rowWeight_eq_sum, ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hdiag])
      (Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hdiag]), ← Finset.sum_add_distrib]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Matrix.trace, diag_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hu : address j.1.1 ∈ unreleasedRows D setup served
    · have hn := projectedTargets_eq_none_of_mem_unreleasedRows D setup served hu
      simp [hn, hu]
    · simp only [hu, ite_false, add_zero]
      split_ifs <;> simp [hdiag]
  change ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
        (projectedTargets D setup served (address q.1)).isSome) σ +
      ENNReal.ofReal releaseConstant * rowWeight (fun q : X × DigestBits =>
        address q.1 ∈ unreleasedRows D setup served) σ ≤ _
  calc _ ≤ ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
          (projectedTargets D setup served (address q.1)).isSome) σ +
        ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
          address q.1 ∈ unreleasedRows D setup served) σ := by
        gcongr
        exact releaseConstant_le_transitionConstant
    _ ≤ _ := by
        rw [← mul_add]
        gcongr

/-- The release weight of a signing call, as a sum over the digest branches of the signing read. -/
theorem releaseWeight_inr_eq_sum (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (served : List HashOutput)
    (σ : Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ) :
    releaseWeight D X setup memo served (.inr request) σ =
      ∑ y, ENNReal.ofReal releaseConstant * potential (occupancyFactor (Y := DigestBits)
        (releasedRows D setup served
          (referenceLedger X (.inr request) (signBranch D setup memo request y) served)))
        (MatrixMap.conj (signBranchKraus D setup.pk memo request y) σ) :=
  tsum_signKraus_eq_sum D setup memo request (fun r τ => ENNReal.ofReal releaseConstant *
    potential (occupancyFactor (Y := DigestBits)
      (releasedRows D setup served (referenceLedger X (.inr request) r served))) τ)
    (fun _ => by rw [potential_zero, mul_zero]) σ

/-- The release charge of a signing call, as a sum over the digest branches of the signing read. -/
theorem releaseCharge_inr_eq_sum (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (served : List HashOutput)
    (σ : Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ) :
    releaseCharge D X setup memo served (.inr request) σ =
      ∑ y, potential (1 - goodProjector (releasedTargets D setup served
          (referenceLedger X (.inr request) (signBranch D setup memo request y) served)))
        (MatrixMap.conj (signBranchKraus D setup.pk memo request y) σ) :=
  tsum_signKraus_eq_sum D setup memo request (fun r τ => potential (1 - goodProjector
    (releasedTargets D setup served (referenceLedger X (.inr request) r served))) τ)
    (fun _ => potential_zero _) σ

/-! ## The per-call bounds -/

open Classical in
/-- **Disagreement at a direct call, off a point set.** If the stock table agrees with the open
table off a set of points, the Kraus weight of the difference between the projected and the stock
direct call is at most the weight outside the good projector plus four times the weight on those
points. -/
theorem krausWeight_projectedKraus_sub_stockKraus_le_of_agree (setup : Setup)
    (memo : Bytes → Digest) (served : List HashOutput) (stock : X → Option DigestBits)
    (p : X → Prop) (agree : ∀ x, ¬ p x → stock x = openOverlay D address setup served x)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    krausWeight (D := QReg.of (Database D DigestBits)) (fun i r =>
        projectedKraus D address setup memo served i r - stockKraus D address setup memo stock i r)
        (.inl ()) σ ≤
      potential (1 - goodProjector (projectedTargets D setup served)) σ +
        4 * rowWeight (fun q : X × DigestBits => p q.1) σ := by
  set T := projectedTargets D setup served
  set U := AdditiveOracle.overlayCompressedKraus address (openOverlay D address setup served)
  set W := AdditiveOracle.overlayCompressedKraus address stock
  set G := (1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ goodProjector T
  set P := rowProjector (fun q : X × DigestBits => p q.1) ⊗ₖ
    (1 : Matrix (Database D DigestBits) (Database D DigestBits) ℂ)
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector T
  have hP : IsStarProjection P := isStarProjection_rowProjector_kronecker_one _
  have hR := MatrixMap.re_trace_conj_mul_projector_sub_le
    (AdditiveOracle.l2_opNorm_overlayCompressedKraus_le_one address stock)
    (AdditiveOracle.l2_opNorm_overlayCompressedKraus_le_one address _) hG hP
    (AdditiveOracle.commute_overlayCompressedKraus_rowProjector_kronecker_one address stock p)
    (AdditiveOracle.commute_overlayCompressedKraus_rowProjector_kronecker_one address _ p)
    (commute_one_kronecker_goodProjector_kronecker_one T _)
    (AdditiveOracle.overlayCompressedKraus_mul_one_sub_rowProjector_kronecker_one_eq address p
      agree) hσ
  have hK : krausWeight (D := QReg.of (Database D DigestBits)) (fun i r =>
        projectedKraus D address setup memo served i r - stockKraus D address setup memo stock i r)
        (.inl ()) σ = ENNReal.ofReal (MatrixMap.conj (U * G - W) σ).trace.re := by
    change ∑' _ : Unit, ENNReal.ofReal (MatrixMap.conj (U * G - W) σ).trace.re = _
    rw [tsum_fintype, Fintype.sum_unique]
  rw [hK, potential_one_sub_eq (isStarProjection_goodProjector T), rowWeight,
    MatrixMap.trace_conj_eq_trace_mul hP, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
      (MatrixMap.re_trace_mul_nonneg hG.one_sub hσ)
      (mul_nonneg (by norm_num) (MatrixMap.re_trace_mul_nonneg hP hσ))]
  exact ENNReal.ofReal_le_ofReal hR

open Classical in
/-- **Disagreement at a direct call.** If the stock table agrees with the open table off the
joint points, the Kraus weight of the difference between the projected and the stock direct call
is at most the weight outside the good projector plus four times the weight on the joint
points. -/
theorem krausWeight_projectedKraus_sub_stockKraus_le (setup : Setup) (memo : Bytes → Digest)
    (key : Digest) (served : List HashOutput) (stock : X → Option DigestBits)
    (agree : ∀ x, ¬ jointPoint setup (fun x => (address x).1) key served x →
      stock x = openOverlay D address setup served x)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    krausWeight (D := QReg.of (Database D DigestBits)) (fun i r =>
        projectedKraus D address setup memo served i r - stockKraus D address setup memo stock i r)
        (.inl ()) σ ≤
      potential (1 - goodProjector (projectedTargets D setup served)) σ +
        4 * rowWeight (fun q : X × DigestBits =>
          jointPoint setup (fun x => (address x).1) key served q.1) σ :=
  krausWeight_projectedKraus_sub_stockKraus_le_of_agree D address setup memo served stock _ agree
    hσ

/-- A direct call increases the occupancy of the unreleased rows by at most its weight on the
query rows at unreleased parents: the projection commutes with the occupancy factor, and the
overlaid call records only on the queried rows. -/
theorem potential_occupancyFactor_projectedDirectKraus_le (setup : Setup)
    (served : List HashOutput)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served))
        (MatrixMap.conj (projectedDirectKraus D address setup served) σ) ≤
      potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served)) σ +
        rowWeight (fun q : X × DigestBits => address q.1 ∈ unreleasedRows D setup served) σ :=
  potential_occupancyFactor_projectedDirectKraus_le_of_targets D address setup served _
    (fun _ hx => projectedTargets_eq_none_of_mem_unreleasedRows D setup served hx) hσ

/-- **The direct step.** A direct call pays the weight outside the good projector out of the
history potential plus its direct charge: the projection followed by the overlaid call moves weight
out of the good subspace only on rows at available parents, and records only on the queried
rows. -/
theorem potential_projectedDirectKraus_le (setup : Setup) (served : List HashOutput)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    potential (1 - goodProjector (projectedTargets D setup served)) σ +
        potential (projectedPotential D setup served)
          (MatrixMap.conj (projectedDirectKraus D address setup served) σ) ≤
      potential (projectedPotential D setup served) σ +
        (ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
            (projectedTargets D setup served (address q.1)).isSome) σ +
          ENNReal.ofReal releaseConstant * rowWeight (fun q : X × DigestBits =>
            address q.1 ∈ unreleasedRows D setup served) σ) := by
  set T := projectedTargets D setup served
  set mask := unreleasedRows D setup served
  set U := AdditiveOracle.overlayCompressedKraus address (openOverlay D address setup served)
  set G := (1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ goodProjector T
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector T
  have hGσ : (MatrixMap.conj G σ).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same _
  have hout : (MatrixMap.conj (projectedDirectKraus D address setup served) σ).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same _
  have split : MatrixMap.conj (projectedDirectKraus D address setup served) σ =
      MatrixMap.conj U (MatrixMap.conj G σ) := by
    rw [projectedDirectKraus, MatrixMap.conj_mul, LinearMap.comp_apply]
  have transition : potential (1 - goodProjector T)
      (MatrixMap.conj (projectedDirectKraus D address setup served) σ) ≤
      ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
        (T (address q.1)).isSome) σ := by
    have h := AdditiveOracle.re_trace_conj_one_kronecker_mul_overlayCompressedKraus_mul_le address
      (openOverlay D address setup served) (goodProjector T) (1 - goodProjector T)
      (fun z => (T z).isSome) transitionConstant
      (fun ρ hρ => re_trace_conj_badTransition_compressedOracle_le T ((2 : ℝ)⁻¹ ^ 128)
        two_inv_pow_lt_one (projectedTargets_card_div_le D setup served) hρ) hσ
    rw [potential, MatrixMap.amplifyLeft_conj, split, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul transitionConstant_nonneg,
      ENNReal.ofReal_toReal (by rw [rowWeight]; exact ENNReal.ofReal_ne_top)]
  have occupancy := potential_occupancyFactor_projectedDirectKraus_le D address setup served hσ
  rw [potential_projectedPotential D setup served hout,
    potential_projectedPotential D setup served hσ]
  calc _ ≤ potential (1 - goodProjector T) σ +
        (ENNReal.ofReal transitionConstant * rowWeight (fun q : X × DigestBits =>
          (T (address q.1)).isSome) σ +
        ENNReal.ofReal releaseConstant * (potential (occupancyFactor (Y := DigestBits) mask) σ +
          rowWeight (fun q : X × DigestBits => address q.1 ∈ mask) σ)) := by
        gcongr
    _ = _ := by ring

/-- **The signing step.** On a publicly separated setup a signing call pays its release weight out
of the history potential plus its release charge: the signing read touches neither a target nor an
unreleased row, and each output moves its released rows from the occupancy into the targets. -/
theorem releaseWeight_add_potential_signKraus_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (request : Message) (served : List HashOutput)
    {σ : Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ}
    (hσ : σ.PosSemidef) :
    releaseWeight D X setup memo served (.inr request) σ +
        ∑' r, potential (projectedPotential D setup (referenceLedger X (.inr request) r served))
          (MatrixMap.conj (signKraus D setup memo request r) σ) ≤
      potential (projectedPotential D setup served) σ +
        releaseCharge D X setup memo served (.inr request) σ := by
  set w := ENNReal.ofReal releaseConstant
  set out := fun r : SigningResult => MatrixMap.conj (signKraus D setup memo request r) σ
  set next := fun r : SigningResult => referenceLedger X (.inr request) r served
  have hout (r : SigningResult) : (out r).PosSemidef := by
    simp only [out, MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same _
  have hsub (r : SigningResult) : ∀ d ∈ served, d ∈ next r := fun d hd => by
    simp only [next]
    rw [referenceLedger_inr (X := X) request r served]
    exact mem_serveSigningDigest_of_mem _ hd
  have step (r : SigningResult) :
      w * potential (occupancyFactor (Y := DigestBits) (releasedRows D setup served (next r)))
          (out r) + potential (projectedPotential D setup (next r)) (out r) ≤
        (potential (1 - goodProjector (projectedTargets D setup served)) (out r) +
          w * potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served))
            (out r)) +
          potential (1 - goodProjector (releasedTargets D setup served (next r))) (out r) := by
    rw [potential_projectedPotential D setup _ (hout r),
      potential_occupancyFactor_unreleasedRows D setup (hsub r) (hout r)]
    have h := potential_one_sub_goodProjector_le_add D setup (hsub r) (hout r)
    calc _ ≤ w * potential (occupancyFactor (Y := DigestBits)
            (releasedRows D setup served (next r))) (out r) +
          ((potential (1 - goodProjector (projectedTargets D setup served)) (out r) +
            potential (1 - goodProjector (releasedTargets D setup served (next r))) (out r)) +
          w * potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup (next r)))
            (out r)) := by gcongr
      _ = _ := by ring
  have good : ∑' r, potential (1 - goodProjector (projectedTargets D setup served)) (out r) ≤
      potential (1 - goodProjector (projectedTargets D setup served)) σ :=
    tsum_potential_branch_le_of_commute (signStep D setup memo request) _
      (branch_signStep D setup memo request) _ (fun r => by
        rw [one_kronecker_one_sub]
        exact (Commute.one_right _).sub_right
          (commute_signKraus_goodProjector D setup separated memo request r served)) hσ
  have occ : ∑' r, potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served))
      (out r) ≤ potential (occupancyFactor (Y := DigestBits) (unreleasedRows D setup served)) σ :=
    tsum_potential_branch_le_of_commute (signStep D setup memo request) _
      (branch_signStep D setup memo request) _
      (fun r => commute_signKraus_occupancyFactor D setup separated memo request r served) hσ
  change (∑' r, w * potential (occupancyFactor (Y := DigestBits)
      (releasedRows D setup served (next r))) (out r)) +
      ∑' r, potential (projectedPotential D setup (next r)) (out r) ≤
    potential (projectedPotential D setup served) σ +
      ∑' r, potential (1 - goodProjector (releasedTargets D setup served (next r))) (out r)
  rw [← tsum_add, potential_projectedPotential D setup served hσ]
  refine (tsum_le_tsum step).trans ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left]
  gcongr

end SLHDSA.SHAKE128s.CanonicalOverlay
