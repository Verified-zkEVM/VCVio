/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.AvailableTarget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.QueryState
public import VCVio.Quantum.Comp.HistoryPotential
public import VCVio.Quantum.Oracle.Compressed.BasisRead
public import VCVio.Quantum.Oracle.Compressed.OverlayKraus
public import VCVio.Quantum.Oracle.Compressed.TargetDatabase

/-!
# The projected open reference over the compressed oracle

The reference runtime of the canonical comparison runs over a compressed random oracle on a finite
base domain `D`. Its database register holds one cell per base input.

* At a direct call it first projects the database onto the good subspace of the targets at
  available parents (`projectedTargets`), and then makes the open-overlay call
  (`projectedDirectKraus`): the call answers inputs whose children are available from the open
  graph table and all other inputs from the compressed oracle.
* At a signing call it reads the message digest from the compressed oracle at the memoized address
  with one Kraus operator per digest branch (`signBranchKraus`), relabels the branch as the signing
  result (`signBranch`), and collects the branches of one result into `signKraus`.

`projectedSteps` packages these as the steps of a history runtime, and `projectedPrefix` stops
it before the call of a given rank.

## Main statements

* `projectedPrefix_branch_redraw`: redrawing a graph coordinate left unavailable by an arrival's
  ledger preserves the arrival's branch, so the arrivals can be charged for a correctly guessed
  hidden cell (`expect_projectedPrefix_unopenedMatch_le`).
* `one_kronecker_uniformAt_mul_projectedKraus`: every Kraus operator commutes with the projector
  onto `|φ₀⟩` at every cell (`preservesZeroPotential_projectedSteps_uniformAt`). From the empty
  database the run therefore never acquires a component along `|φ₀⟩`
  (`potential_projectedPrefix_branch_uniformAt_eq_zero`).
* `commute_signBranchKraus_goodProjector` and `commute_signBranchKraus_occupancyFactor`: on a
  publicly separated setup every digest branch of the signing read touches a cell with neither a
  target nor a structural parse. The same holds for the Kraus operator of each signing result
  (`commute_signKraus_goodProjector`, `commute_signKraus_occupancyFactor`).
* `tsum_signKraus_eq_sum`: a functional summed over the signing results is the sum over the
  digest branches of the read.
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

variable (D : Finset Bytes)

/-! ## Targets and unreleased rows -/

/-- The target family of the good projector at a ledger: each base input parsed at an available
parent is given the truncation fibre of that parent's cell. -/
@[expose]
noncomputable def projectedTargets (setup : Setup) (served : List HashOutput) :
    D → Option (Finset DigestBits) :=
  fun x => (availableParentTarget setup served x.1).map targetFiber

/-- The base inputs that parse at a parent still unavailable at the ledger. -/
@[expose]
noncomputable def unreleasedRows (setup : Setup) (served : List HashOutput) : Finset D := by
  classical
  exact Finset.univ.filter fun x => ∃ parsed, parseInput setup.publicSeed x.1 = some parsed ∧
    ¬ available setup served (.structural parsed.parent)

/-- The targets are independent of each unavailable coordinate. -/
theorem projectedTargets_redraw (setup : Setup) (served : List HashOutput) (i : Node)
    (v : Digest) (hi : ¬ available setup served i) :
    projectedTargets D (redraw setup i v) served = projectedTargets D setup served := by
  unfold projectedTargets
  rw [availableParentTarget_redraw setup served i v hi]

/-- Targets persist, with the same fibre, along a growing ledger. -/
theorem projectedTargets_mono (setup : Setup) {served served' : List HashOutput}
    (hsub : ∀ d ∈ served, d ∈ served') (x : D) (t : Finset DigestBits)
    (ht : projectedTargets D setup served x = some t) :
    projectedTargets D setup served' x = some t := by
  unfold projectedTargets at ht ⊢
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ht
  rw [availableParentTarget_mono setup hsub _ _ hp, Option.map_some]

/-- Every target set has density `2⁻¹ ^ 128`. -/
theorem projectedTargets_card_div_le (setup : Setup) (served : List HashOutput) (x : D)
    (t : Finset DigestBits) (h : projectedTargets D setup served x = some t) :
    (t.card : ℝ) / Fintype.card DigestBits ≤ 2⁻¹ ^ 128 := by
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (card_targetFiber_div p).le

/-- An unreleased row has no target. -/
theorem projectedTargets_eq_none_of_mem_unreleasedRows (setup : Setup)
    (served : List HashOutput) {x : D} (hx : x ∈ unreleasedRows D setup served) :
    projectedTargets D setup served x = none := by
  classical
  simp only [unreleasedRows, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨parsed, hparse, hclosed⟩ := hx
  cases ht : availableParentTarget setup served x.1 with
  | none => simp [projectedTargets, ht]
  | some t =>
    obtain ⟨parsed', hparse', havail, -⟩ :=
      (availableParentTarget_eq_some_iff setup served _ t).1 ht
    rw [hparse] at hparse'
    cases hparse'
    exact absurd havail hclosed

/-- Rows only leave the unreleased set along a growing ledger. -/
theorem unreleasedRows_subset (setup : Setup) {served served' : List HashOutput}
    (hsub : ∀ d ∈ served, d ∈ served') :
    unreleasedRows D setup served' ⊆ unreleasedRows D setup served := by
  classical
  intro x hx
  simp only [unreleasedRows, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨parsed, hparse, hclosed⟩ := hx
  exact ⟨parsed, hparse, fun h => hclosed (CanonicalAvailability.available_mono _ hsub _ h)⟩

/-- Message-digest rows have no target on a publicly separated setup. -/
theorem projectedTargets_messageInput (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (x : D) (nonce : Digest) (frame : Bytes)
    (hx : x.1 = Hashing.messageInput nonce setup.pk frame) :
    projectedTargets D setup served x = none := by
  rw [projectedTargets, hx, availableParentTarget_messageInput setup separated, Option.map_none]

/-- Message-digest rows are not unreleased on a publicly separated setup. -/
theorem notMem_unreleasedRows_messageInput (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (x : D) (nonce : Digest) (frame : Bytes)
    (hx : x.1 = Hashing.messageInput nonce setup.pk frame) :
    x ∉ unreleasedRows D setup served := by
  classical
  simp only [unreleasedRows, Finset.mem_filter, Finset.mem_univ, true_and, hx, not_exists,
    not_and]
  intro parsed hparse _
  exact HashSeparation.message_tweakable_ne (pk := setup.pk) separated
    (withinBounds_structural parsed.parent) (parseInput_sound hparse).symm

/-! ## The direct call -/

variable {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-- The open graph table on adversary inputs, in bit representation. -/
@[expose]
noncomputable def openOverlay (setup : Setup) (served : List HashOutput) :
    X → Option DigestBits :=
  fun x => (openAt setup served (address x).1).map bitsEquiv

/-- The Kraus operator of a direct call: project onto the good subspace of the targets, then make
the open-overlay call to the compressed oracle. -/
@[expose]
noncomputable def projectedDirectKraus (setup : Setup) (served : List HashOutput) :
    Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ :=
  AdditiveOracle.overlayCompressedKraus address (openOverlay D address setup served) *
    ((1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ
      goodProjector (projectedTargets D setup served))

/-- The direct Kraus operator is independent of each unavailable coordinate. -/
theorem projectedDirectKraus_redraw (setup : Setup) (served : List HashOutput) (i : Node)
    (v : Digest) (hi : ¬ available setup served i) :
    projectedDirectKraus D address (redraw setup i v) served =
      projectedDirectKraus D address setup served := by
  unfold projectedDirectKraus openOverlay
  rw [projectedTargets_redraw D setup served i v hi, openAt_redraw setup served i v hi]

/-- The direct Kraus operator is a contraction. -/
theorem posSemidef_one_sub_conjTranspose_projectedDirectKraus_mul_self (setup : Setup)
    (served : List HashOutput) :
    (1 - (projectedDirectKraus D address setup served)ᴴ *
      projectedDirectKraus D address setup served).PosSemidef := by
  set P := (1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ
    goodProjector (projectedTargets D setup served)
  have hP : IsStarProjection P := isStarProjection_one_kronecker_goodProjector _
  have hK : (projectedDirectKraus D address setup served)ᴴ *
      projectedDirectKraus D address setup served = P := by
    rw [projectedDirectKraus, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P,
      AdditiveOracle.conjTranspose_overlayCompressedKraus_mul_self, Matrix.one_mul,
      ← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub_iff.2 hP
  rw [hK, ← hQ.isIdempotentElem.eq]
  nth_rw 1 [← hQ.isSelfAdjoint.star_eq]
  exact posSemidef_conjTranspose_mul_self _

open SLHDSA.SHAKE128s.AdaptiveFors QuantumRuntime in
open scoped Matrix.Norms.L2Operator in
/-- A direct call of the projected reference raises the occupancy of a mask without projected
targets by at most the weight of its input on the rows whose base address lies in the mask: the
good projector commutes with the occupancy factor, and the overlaid call records only on the
queried rows. -/
theorem potential_occupancyFactor_projectedDirectKraus_le_of_targets (setup : Setup)
    (served : List HashOutput) (mask : Finset D)
    (hmask : ∀ x ∈ mask, projectedTargets D setup served x = none)
    {σ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hσ : σ.PosSemidef) :
    potential (occupancyFactor (Y := DigestBits) mask)
        (MatrixMap.conj (projectedDirectKraus D address setup served) σ) ≤
      potential (occupancyFactor (Y := DigestBits) mask) σ +
        rowWeight (fun q : X × DigestBits => address q.1 ∈ mask) σ := by
  set T := projectedTargets D setup served
  set G := (1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ goodProjector T
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector T
  have hGσ : (MatrixMap.conj G σ).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same _
  have split : MatrixMap.conj (projectedDirectKraus D address setup served) σ =
      MatrixMap.conj (AdditiveOracle.overlayCompressedKraus address
        (openOverlay D address setup served)) (MatrixMap.conj G σ) := by
    rw [projectedDirectKraus, MatrixMap.conj_mul, LinearMap.comp_apply]
  have hcomm : Commute (goodProjector T) (occupancyFactor (Y := DigestBits) mask) :=
    commute_goodProjector_occupancyFactor T mask hmask
  have h := occupancyPotential_overlayCall_le_rowWeight address
    (openOverlay D address setup served) mask hGσ
  dsimp only at h
  rw [AdditiveOracle.branch_run₂_overlayCall_compressedRuntime, ← split] at h
  refine h.trans (add_le_add ?_ ?_)
  · refine potential_conj_le_of_commute _ G hG.norm_le ?_ hσ
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, hcomm.eq]
  · exact rowWeight_conj_le_of_commute _ G hG.norm_le
      (commute_one_kronecker_goodProjector_kronecker_one T _).symm hσ

/-! ## Row weights of direct calls -/

/-- The weight of a direct-call input on the rows whose query point satisfies `row`; a signing call
has no weight. -/
@[expose]
noncomputable def directRowWeight (row : X → Prop) [DecidablePred row] : List HashOutput →
    (i : (referenceSpec X).Port) →
    Matrix ((referenceSpec X).In i × Database D DigestBits)
      ((referenceSpec X).In i × Database D DigestBits) ℂ → ℝ≥0∞
  | _, .inl _, σ => QuantumRuntime.rowWeight (fun q : X × DigestBits => row q.1) σ
  | _, .inr _, _ => 0

/-- A direct call is weighted on the rows of its query points that satisfy `row`. -/
@[simp]
theorem directRowWeight_inl (row : X → Prop) [DecidablePred row] (h : List HashOutput) (u : Unit)
    (σ : Matrix ((referenceSpec X).In (.inl u) × Database D DigestBits)
      ((referenceSpec X).In (.inl u) × Database D DigestBits) ℂ) :
    directRowWeight D row h (.inl u) σ =
      QuantumRuntime.rowWeight (fun q : X × DigestBits => row q.1) σ :=
  rfl

/-- A signing call has no row weight. -/
@[simp]
theorem directRowWeight_inr (row : X → Prop) [DecidablePred row] (h : List HashOutput)
    (m : Message) (σ : Matrix ((referenceSpec X).In (.inr m) × Database D DigestBits)
      ((referenceSpec X).In (.inr m) × Database D DigestBits) ℂ) :
    directRowWeight D row h (.inr m) σ = 0 :=
  rfl

/-- The zero input has no row weight. -/
@[simp]
theorem directRowWeight_zero (row : X → Prop) [DecidablePred row] (h : List HashOutput)
    (i : (referenceSpec X).Port) : directRowWeight D row h i 0 = 0 := by
  cases i with
  | inl u =>
    change QuantumRuntime.rowWeight (fun q : X × DigestBits => row q.1)
      (0 : Matrix ((X × DigestBits) × Database D DigestBits)
        ((X × DigestBits) × Database D DigestBits) ℂ) = 0
    rw [QuantumRuntime.rowWeight_eq_sum]
    simp
  | inr m => rfl

/-! ## The signing read -/

/-- The signing result of a valid frame whose message digest reads as `out`. -/
@[expose]
noncomputable def signDraw (setup : Setup) (memo : Bytes → Digest) (frame : Bytes)
    (out : HashOutput) : SigningResult :=
  (some (memo frame, out), assembleSignature setup (some (memo frame, out)))

/-- The message digest of a digest branch: the branch itself in the base domain, and a fixed
default outside it. -/
@[expose]
noncomputable def signOut (pk : PublicKey) (memo : Bytes → Digest) (frame : Bytes)
    (y : DigestBits) : HashOutput :=
  if Hashing.messageInput (memo frame) pk frame ∈ D then bitsEquiv.symm y
    else Classical.arbitrary HashOutput

/-- The signing result reported by a digest branch. -/
@[expose]
noncomputable def signBranch (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (y : DigestBits) : SigningResult :=
  match request.frame with
  | none => (none, none)
  | some frame => signDraw setup memo frame (signOut D setup.pk memo frame y)

/-- The digest draw reported by a digest branch of the signing read depends on the setup only
through its public key. -/
theorem signBranch_fst (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (y : DigestBits) :
    (signBranch D setup memo request y).1 =
      request.frame.map fun frame => (memo frame, signOut D setup.pk memo frame y) := by
  unfold signBranch
  rcases request.frame with _ | frame <;> rfl

/-- The Kraus operator of a digest branch of the signing read: the basis-read block at the
memoized message-digest input inside the base domain; otherwise a single branch acting as the
identity. -/
@[expose]
noncomputable def signBranchKraus (pk : PublicKey) (memo : Bytes → Digest) (request : Message)
    (y : DigestBits) :
    Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ :=
  match request.frame with
  | none => if y = 0 then 1 else 0
  | some frame =>
    if h : Hashing.messageInput (memo frame) pk frame ∈ D then
      (1 : Matrix Unit Unit ℂ) ⊗ₖ compressedBasisReadBlock ⟨_, h⟩ y
    else if y = 0 then 1 else 0

private theorem sum_ite_zero_conjTranspose_mul_self {n : Type} [Fintype n] [DecidableEq n] :
    ∑ y : DigestBits, (if y = 0 then (1 : Matrix n n ℂ) else 0)ᴴ *
      (if y = 0 then (1 : Matrix n n ℂ) else 0) = 1 := by
  simp only [apply_ite conjTranspose, conjTranspose_one, conjTranspose_zero, ite_mul,
    Matrix.one_mul, Matrix.zero_mul]
  exact Fintype.sum_ite_eq' 0 _ |>.trans (by simp)

/-- The digest-branch Kraus operators form a complete family. -/
theorem sum_conjTranspose_signBranchKraus_mul_self (pk : PublicKey) (memo : Bytes → Digest)
    (request : Message) :
    ∑ y, (signBranchKraus D pk memo request y)ᴴ * signBranchKraus D pk memo request y = 1 := by
  classical
  unfold signBranchKraus
  rcases request.frame with _ | frame
  · exact sum_ite_zero_conjTranspose_mul_self
  · dsimp only
    split_ifs with h
    · simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul]
      have hsum : ∑ y : DigestBits, (1 : Matrix Unit Unit ℂ) ⊗ₖ
          ((compressedBasisReadBlock (⟨_, h⟩ : D) y)ᴴ *
            compressedBasisReadBlock (⟨_, h⟩ : D) y) = (1 : Matrix Unit Unit ℂ) ⊗ₖ
            ∑ y : DigestBits, (compressedBasisReadBlock (⟨_, h⟩ : D) y)ᴴ *
              compressedBasisReadBlock (⟨_, h⟩ : D) y := by
        ext ⟨a, d⟩ ⟨a', d'⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
      rw [hsum, sum_conjTranspose_compressedBasisReadBlock_mul_self, one_kronecker_one]
    · exact sum_ite_zero_conjTranspose_mul_self

/-- Two distinct digest branches reporting the same signing result do not both have a nonzero
Kraus operator: inside the base domain the result determines the branch. -/
theorem signBranchKraus_eq_zero_or_of_signBranch_eq (setup : Setup) (memo : Bytes → Digest)
    (request : Message) {y y' : DigestBits} (hne : y ≠ y')
    (h : signBranch D setup memo request y = signBranch D setup memo request y') :
    signBranchKraus D setup.pk memo request y = 0 ∨
      signBranchKraus D setup.pk memo request y' = 0 := by
  have scalar : ∀ y y' : DigestBits, y ≠ y' → (if y = 0 then (1 : Matrix (Unit ×
      Database D DigestBits) (Unit × Database D DigestBits) ℂ) else 0) = 0 ∨
      (if y' = 0 then (1 : Matrix (Unit × Database D DigestBits)
        (Unit × Database D DigestBits) ℂ) else 0) = 0 := fun y y' hne => by
    by_cases hy : y = 0
    · exact Or.inr (ite_eq_right_iff.2 fun hy' => absurd (hy.trans hy'.symm) hne)
    · exact Or.inl (ite_eq_right_iff.2 fun h => absurd h hy)
  unfold signBranch at h
  unfold signBranchKraus
  rcases hf : request.frame with _ | frame
  · exact scalar y y' hne
  · simp only [hf] at h
    dsimp only
    by_cases hD : Hashing.messageInput (memo frame) setup.pk frame ∈ D
    · have hout := congrArg (fun r : SigningResult => r.1) h
      simp only [signDraw, signOut, ite_eq_left hD, Option.some.injEq, Prod.mk.injEq,
        true_and] at hout
      exact absurd (bitsEquiv.symm.injective hout) hne
    · rw [dite_eq_right hD, dite_eq_right hD]
      exact scalar y y' hne

/-- The Kraus operator of a signing result: the sum of the Kraus operators of the digest branches
reporting it. At most one of them is nonzero. -/
@[expose]
noncomputable def signKraus (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (r : SigningResult) :
    Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ :=
  ∑ y, if signBranch D setup memo request y = r then
    signBranchKraus D setup.pk memo request y else 0

private theorem conj_sum_ite_of_pairwise {ι n m : Type*} [Fintype ι] [Fintype m]
    (p : ι → Prop) [DecidablePred p] (K : ι → Matrix n m ℂ)
    (hK : ∀ y y', p y → p y' → y ≠ y' → K y = 0 ∨ K y' = 0) :
    MatrixMap.conj (∑ y, if p y then K y else 0) =
      ∑ y, if p y then MatrixMap.conj (K y) else 0 := by
  by_cases hall : ∀ y, p y → K y = 0
  · rw [Finset.sum_eq_zero fun y _ => by rw [ite_eq_right_iff]; exact hall y,
      Finset.sum_eq_zero fun y _ => by
        rw [ite_eq_right_iff]; exact fun hy => by rw [hall y hy, MatrixMap.conj_zero],
      MatrixMap.conj_zero]
  · push Not at hall
    obtain ⟨y₀, hp₀, hne⟩ := hall
    have hzero : ∀ y, y ≠ y₀ → (if p y then K y else 0) = 0 := fun y hy => by
      rw [ite_eq_right_iff]
      exact fun hp => (hK y₀ y hp₀ hp (Ne.symm hy)).resolve_left hne
    rw [Finset.sum_eq_single y₀ (fun y _ hy => hzero y hy) (by simp),
      Finset.sum_eq_single y₀ (fun y _ hy => by
        have h := hzero y hy
        split_ifs at h ⊢ with hp
        · rw [h, MatrixMap.conj_zero]
        · rfl) (by simp)]
    simp only [hp₀, ↓reduceIte]

/-- Conjugating by the Kraus operator of a signing result sums the conjugations by the Kraus
operators of the digest branches reporting it. -/
theorem conj_signKraus (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (r : SigningResult) :
    MatrixMap.conj (signKraus D setup memo request r) =
      ∑ y, if signBranch D setup memo request y = r then
        MatrixMap.conj (signBranchKraus D setup.pk memo request y) else 0 :=
  conj_sum_ite_of_pairwise _ _ fun _ _ hy hy' hne =>
    signBranchKraus_eq_zero_or_of_signBranch_eq D setup memo request hne (hy.trans hy'.symm)

/-- Conjugating a state by the Kraus operator of a signing result sums its conjugations by the
Kraus operators of the digest branches reporting it. -/
theorem conj_signKraus_apply (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (r : SigningResult)
    (σ : Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ) :
    MatrixMap.conj (signKraus D setup memo request r) σ =
      ∑ y, if signBranch D setup memo request y = r then
        MatrixMap.conj (signBranchKraus D setup.pk memo request y) σ else 0 := by
  -- Proved directly at the matrix level: deriving it from `conj_signKraus` by applying the
  -- linear-map sum over `DigestBits` makes the kernel check recurse too deeply.
  have hzero (y : DigestBits) (h : signBranchKraus D setup.pk memo request y = 0) :
      MatrixMap.conj (signBranchKraus D setup.pk memo request y) σ = 0 := by
    simp [h]
  by_cases hall : ∀ y, signBranch D setup memo request y = r →
      signBranchKraus D setup.pk memo request y = 0
  · rw [signKraus, Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 (hall y),
      Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 fun h => hzero y (hall y h)]
    simp
  · push Not at hall
    obtain ⟨y₀, hb₀, hne⟩ := hall
    have hother : ∀ y, y ≠ y₀ → signBranch D setup memo request y = r →
        signBranchKraus D setup.pk memo request y = 0 := fun y hy hb =>
      (signBranchKraus_eq_zero_or_of_signBranch_eq D setup memo request hy
        (hb.trans hb₀.symm)).resolve_right hne
    rw [signKraus, Finset.sum_eq_single y₀ (fun y _ hy => ite_eq_right_iff.2 (hother y hy))
        (by simp),
      Finset.sum_eq_single y₀ (fun y _ hy => ite_eq_right_iff.2 fun h => hzero y (hother y hy h))
        (by simp)]
    simp only [hb₀, ↓reduceIte]

/-- The signing read: the digest-branch measurement, reporting each branch as its signing
result. -/
noncomputable def signStep (setup : Setup) (memo : Bytes → Digest) (request : Message) :
    SubInstrument (Unit × Database D DigestBits) (Unit × Database D DigestBits) SigningResult :=
  (SubInstrument.ofKraus (signBranchKraus D setup.pk memo request)
    (sum_conjTranspose_signBranchKraus_mul_self D setup.pk memo request)).map
      (signBranch D setup memo request)

/-- Each branch of the signing read is conjugation by the Kraus operator of its result. -/
theorem branch_signStep (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (r : SigningResult) :
    (signStep D setup memo request).branch r =
      MatrixMap.conj (signKraus D setup memo request r) := by
  classical
  rw [signStep, SubInstrument.map, DSubInstrument.branch_map_apply_univ, conj_signKraus]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- The signing read reads the memo only at the requested frame. -/
theorem signStep_congr (setup : Setup) (memo memo' : Bytes → Digest) (request : Message)
    (agree : ∀ f, request.frame = some f → memo f = memo' f) :
    signStep D setup memo request = signStep D setup memo' request := by
  cases hf : request.frame with
  | none =>
    unfold signStep signBranchKraus signBranch
    simp only [hf]
  | some f =>
    unfold signStep signBranchKraus signBranch signDraw signOut
    simp only [hf, agree f hf]

private theorem tsum_sum_ite_of_pairwise {ι β M : Type*} [Fintype ι] [DecidableEq β]
    [AddCommMonoid M] (b : ι → β) (L : ι → M) (w : β → M → ℝ≥0∞) (hw : ∀ r, w r 0 = 0)
    (hL : ∀ y y', b y = b y' → y ≠ y' → L y = 0 ∨ L y' = 0) :
    ∑' r, w r (∑ y, if b y = r then L y else 0) = ∑ y, w (b y) (L y) := by
  have point (r : β) : w r (∑ y, if b y = r then L y else 0) =
      ∑ y, if b y = r then w r (L y) else 0 := by
    by_cases hex : ∃ y₀, b y₀ = r ∧ L y₀ ≠ 0
    · obtain ⟨y₀, hb, hL₀⟩ := hex
      have hzero : ∀ y, y ≠ y₀ → b y = r → L y = 0 := fun y hy hby =>
        (hL y y₀ (hby.trans hb.symm) hy).resolve_right hL₀
      rw [Finset.sum_eq_single y₀ (fun y _ hy => ite_eq_right_iff.2 (hzero y hy)) (by simp),
        Finset.sum_eq_single y₀ (fun y _ hy => ite_eq_right_iff.2 fun h => by
          rw [hzero y hy h, hw]) (by simp)]
      simp only [hb, ↓reduceIte]
    · push Not at hex
      rw [Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 (hex y), hw]
      exact (Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 fun h => by rw [hex y h, hw]).symm
  simp_rw [point]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_eq_single (b y) fun r hr => ite_eq_right_iff.2 fun h => absurd h.symm hr]
  simp

/-- **Digest branches.** A functional vanishing at zero, summed over the signing results of the
read, is its sum over the digest branches, each evaluated at the branch's result. -/
theorem tsum_signKraus_eq_sum (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (w : SigningResult → Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ →
      ℝ≥0∞) (hw : ∀ r, w r 0 = 0)
    (σ : Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ) :
    ∑' r, w r (MatrixMap.conj (signKraus D setup memo request r) σ) =
      ∑ y, w (signBranch D setup memo request y)
        (MatrixMap.conj (signBranchKraus D setup.pk memo request y) σ) := by
  have hzero (y : DigestBits) (h : signBranchKraus D setup.pk memo request y = 0) :
      MatrixMap.conj (signBranchKraus D setup.pk memo request y) σ = 0 := by
    simp [h]
  rw [tsum_congr fun r => congrArg (w r) (conj_signKraus_apply D setup memo request r σ)]
  refine tsum_sum_ite_of_pairwise _ _ w hw fun y y' hb hne => ?_
  exact (signBranchKraus_eq_zero_or_of_signBranch_eq D setup memo request hne hb).imp
    (hzero y) (hzero y')

/-! ## Steps of the projected reference -/

/-- The Kraus operator of each result of each port of the projected reference. -/
@[expose]
noncomputable def projectedKraus (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) : (i : (referenceSpec X).Port) → (referenceSpec X).Result i →
      Matrix ((referenceSpec X).Out i × Database D DigestBits)
        ((referenceSpec X).In i × Database D DigestBits) ℂ
  | .inl _, _ => projectedDirectKraus D address setup served
  | .inr request, r => signKraus D setup memo request r

@[simp]
theorem projectedKraus_inl (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput)
    (u : Unit) (r : (referenceSpec X).Result (.inl u)) :
    projectedKraus D address setup memo served (.inl u) r =
      projectedDirectKraus D address setup served :=
  rfl

@[simp]
theorem projectedKraus_inr (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput)
    (request : Message) (r : (referenceSpec X).Result (.inr request)) :
    projectedKraus D address setup memo served (.inr request) r =
      signKraus D setup memo request r :=
  rfl

/-- The steps of the projected reference at a ledger. -/
noncomputable def projectedSteps (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) : (i : (referenceSpec X).Port) →
      SubInstrument ((referenceSpec X).In i × Database D DigestBits)
        ((referenceSpec X).Out i × Database D DigestBits) ((referenceSpec X).Result i)
  | .inl _ => SubInstrument.ofMap (MatrixMap.conj (projectedDirectKraus D address setup served))
      (MatrixMap.isCP_conj _) (MatrixMap.isTNI_conj
        (posSemidef_one_sub_conjTranspose_projectedDirectKraus_mul_self D address setup served))
  | .inr request => signStep D setup memo request

/-- Each branch of each step is conjugation by its Kraus operator. -/
theorem projectedSteps_kraus (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput)
    (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i) :
    (projectedSteps D address setup memo served i).branch r =
      MatrixMap.conj (projectedKraus D address setup memo served i r) := by
  cases i with
  | inl u => rfl
  | inr request => exact branch_signStep D setup memo request r

/-- The direct step of the projected reference does not read the memo. -/
theorem projectedSteps_inl_congr (setup : Setup) (memo memo' : Bytes → Digest)
    (served : List HashOutput) (u : Unit) :
    projectedSteps D address setup memo served (.inl u) =
      projectedSteps D address setup memo' served (.inl u) := by
  unfold projectedSteps; rfl

/-- The signing step of the projected reference is the signing read. -/
@[simp]
theorem projectedSteps_inr (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput)
    (request : Message) :
    projectedSteps D address setup memo served (.inr request) =
      signStep D setup memo request := by
  unfold projectedSteps; rfl

/-! ## Redraw invariance -/

private theorem signDraw_redraw (setup : Setup) (served : List HashOutput) (i : Node)
    (v : Digest) (memo : Bytes → Digest) (frame : Bytes) (out : HashOutput)
    (h : ¬ available setup (serveSigningDigest served (some (memo frame, out))) i) :
    signDraw (redraw setup i v) memo frame out = signDraw setup memo frame out := by
  unfold signDraw
  rw [assembleSignature_redraw setup served i v _ h]

/-- A signing Kraus operator is independent of a coordinate that stays unavailable after its
result. -/
theorem signKraus_redraw (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (r : SigningResult) (served : List HashOutput) (i : Node) (v : Digest)
    (hr : ¬ available setup (serveSigningDigest served r.1) i) :
    signKraus D (redraw setup i v) memo request r = signKraus D setup memo request r := by
  classical
  have hi : ¬ available setup served i := fun ha => hr
    (CanonicalAvailability.available_mono _ (fun _ hd => mem_serveSigningDigest_of_mem _ hd) _ ha)
  have hpk := pk_redraw setup served i v hi
  have key (y : DigestBits) : signBranch D (redraw setup i v) memo request y = r ↔
      signBranch D setup memo request y = r := by
    unfold signBranch
    rcases request.frame with _ | frame
    · exact Iff.rfl
    · dsimp only
      rw [hpk]
      have hdraw (out : HashOutput) (he : signDraw setup memo frame out = r ∨
          signDraw (redraw setup i v) memo frame out = r) :
          signDraw (redraw setup i v) memo frame out = signDraw setup memo frame out := by
        refine signDraw_redraw setup served i v memo frame out ?_
        have h1 : r.1 = some (memo frame, out) := by rcases he with he | he <;> rw [← he] <;> rfl
        rwa [h1] at hr
      exact ⟨fun he => (hdraw _ (Or.inr he)) ▸ he, fun he => (hdraw _ (Or.inl he)).trans he⟩
  unfold signKraus
  rw [hpk]
  exact Finset.sum_congr rfl fun y _ => if_congr (key y) rfl rfl

/-- A branch of a step is independent of a coordinate that stays unavailable after it. -/
theorem projectedSteps_branch_redraw (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) (i : Node) (v : Digest) (port : (referenceSpec X).Port)
    (r : (referenceSpec X).Result port)
    (hr : ¬ available setup (referenceLedger X port r served) i) :
    (projectedSteps D address (redraw setup i v) memo served port).branch r =
      (projectedSteps D address setup memo served port).branch r := by
  rw [projectedSteps_kraus, projectedSteps_kraus]
  cases port with
  | inl u =>
    rw [referenceLedger_inl] at hr
    exact congrArg MatrixMap.conj (projectedDirectKraus_redraw D address setup served i v hr)
  | inr request =>
    rw [referenceLedger_inr] at hr
    exact congrArg MatrixMap.conj (signKraus_redraw D setup memo request r served i v hr)

open QuantumComp in
/-- The exact incoming-state instrument of the projected reference before the call of the given
rank among the selected ports, started at a ledger. -/
@[expose]
noncomputable def projectedPrefix {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (select : (referenceSpec X).Port → Bool) (setup : Setup) (memo : Bytes → Digest)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (rank : ℕ) :
    ArrivalInstrument (spec := referenceSpec X) (H := List HashOutput) A
      (QReg.of (Database D DigestBits)) :=
  rankPrefix _ select (fun _ _ h => h) (referenceLedger X) (fun o _ => (I o).frame _)
    (fun k E e h => (QuantumRuntime.mk (QReg.of (Database D DigestBits))
      (SubState.basis Database.empty) (projectedSteps D address setup memo h)).queryStep k E e)
    x served rank

open QuantumComp in
/-- At an arrival whose ledger leaves a coordinate unavailable, redrawing it preserves the
complete incoming substate of the projected reference. -/
theorem projectedPrefix_branch_redraw {L : LocalSig} (I : L.Interp) {Z : QReg → Type}
    {A : QReg} (select : (referenceSpec X).Port → Bool) (setup : Setup) (memo : Bytes → Digest)
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (rank : ℕ)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (i : Node) (v : Digest)
    (hi : ¬ available setup a.history i) :
    (projectedPrefix D address I select (redraw setup i v) memo (x (redraw setup i v).pk)
      served rank).branch a =
    (projectedPrefix D address I select setup memo (x setup.pk) served rank).branch a := by
  rw [pk_redraw setup a.history i v hi]
  unfold projectedPrefix
  refine rankPrefix_branch_eq_of_hidden _ _ _ _ _ _ _ _
    (fun h => ¬ available setup h i) (fun _ _ _ h => h)
    (fun k r h hj ha => hj (referenceLedger_available X setup i k r h ha))
    (fun _ _ _ _ => rfl) ?_ _ _ _ _ hi
  intro B k E e r h hr
  apply LinearMap.ext
  intro M
  rw [QuantumRuntime.queryStep_branch_apply, QuantumRuntime.queryStep_branch_apply,
    DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
  rw [projectedSteps_branch_redraw D address setup memo h i v k r hr]

open Classical in
/-- Over uniformly sampled graph cells, each fixed family of arrivals of the projected reference
can be charged for a correctly guessed hidden cell by the inverse digest cardinality. -/
theorem expect_projectedPrefix_unopenedMatch_le {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} {H : Type*} [Fintype H]
    (select : (referenceSpec X).Port → Bool) (memo : Bytes → Digest)
    (prf publicSeed : Digest) (padding : Padding)
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (rank : ℕ)
    (arrival : H → QueryArrival (referenceSpec X) (List HashOutput))
    (initial : SubState (A × Database D DigestBits))
    (weight : (h : H) → SubState ((arrival h).input × Database D DigestBits) → X → ℝ)
    (nonneg : ∀ h state point, 0 ≤ weight h state point) :
    let setup : Cells → Setup := fun s => ⟨prf, publicSeed, (s, padding)⟩
    let mass := fun (s : Cells) (h : H) =>
      weight h ((projectedPrefix D address I select (setup s) memo (x (setup s).pk) served
        rank).post initial (arrival h))
    (𝔼 s : Cells, ∑ h, ∑ point,
      if HiddenRelease.UnopenedMatch (opened (setup s) (arrival h).history) s
          (locateGuess publicSeed (address point).1) then mass s h point else 0) ≤
      (𝔼 s : Cells, ∑ h, ∑ point, mass s h point) / Fintype.card Digest :=
  expect_prefix_unopenedMatch_le_of_redraw (fun p => (address p).1) prf publicSeed padding
    (fun setup => projectedPrefix D address I select setup memo (x setup.pk) served rank)
    (fun setup a i v hi => projectedPrefix_branch_redraw D address I select setup memo x served
      rank a i v hi) arrival initial weight nonneg

/-! ## Commutation with cell projectors -/

/-- A digest-branch Kraus operator of the signing read commutes with `1 ⊗ M` whenever every
basis-read block at the message-digest cell does. -/
theorem commute_signBranchKraus_one_kronecker (pk : PublicKey) (memo : Bytes → Digest)
    (request : Message) (y : DigestBits)
    {M : Matrix (Database D DigestBits) (Database D DigestBits) ℂ}
    (hM : ∀ frame, request.frame = some frame →
      ∀ (h : Hashing.messageInput (memo frame) pk frame ∈ D) (y : DigestBits),
        Commute (compressedBasisReadBlock (⟨_, h⟩ : D) y) M) :
    Commute (signBranchKraus D pk memo request y) ((1 : Matrix Unit Unit ℂ) ⊗ₖ M) := by
  have scalar : Commute (if y = 0 then (1 : Matrix (Unit × Database D DigestBits)
      (Unit × Database D DigestBits) ℂ) else 0) ((1 : Matrix Unit Unit ℂ) ⊗ₖ M) := by
    split_ifs
    · exact Commute.one_left _
    · exact Commute.zero_left _
  unfold signBranchKraus
  rcases hf : request.frame with _ | frame
  · exact scalar
  · dsimp only
    by_cases hD : Hashing.messageInput (memo frame) pk frame ∈ D
    · rw [dite_eq_left hD, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
        (hM frame hf hD y).eq]
    · rw [dite_eq_right hD]
      exact scalar

/-- A signing Kraus operator commutes with every operator commuting with the Kraus operators of
all of its digest branches. -/
theorem commute_signKraus_of_signBranchKraus (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (r : SigningResult)
    {N : Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ}
    (hN : ∀ y, Commute (signBranchKraus D setup.pk memo request y) N) :
    Commute (signKraus D setup memo request r) N :=
  Commute.sum_left _ _ _ fun y _ => by
    split_ifs
    · exact hN y
    · exact Commute.zero_left _

/-- A digest-branch Kraus operator of the signing read commutes with the projector onto `|φ₀⟩`
at every cell. -/
theorem commute_signBranchKraus_uniformAt (pk : PublicKey) (memo : Bytes → Digest)
    (request : Message) (y : DigestBits) (z : D) :
    Commute (signBranchKraus D pk memo request y)
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ uniformAt DigestBits z) :=
  commute_signBranchKraus_one_kronecker D pk memo request y fun _ _ _ _ =>
    commute_compressedBasisReadBlock _ _ (commute_compressedOracle_uniformAt z)

/-- On a publicly separated setup a digest-branch Kraus operator of the signing read commutes
with the good projector of the targets at every ledger: the message-digest cell it reads has no
target. -/
theorem commute_signBranchKraus_goodProjector (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (request : Message) (y : DigestBits) (served : List HashOutput) :
    Commute (signBranchKraus D setup.pk memo request y)
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ goodProjector (projectedTargets D setup served)) :=
  commute_signBranchKraus_one_kronecker D setup.pk memo request y fun frame _ h _ =>
    commute_compressedBasisReadBlock_piKron _ _ (by
      rw [projectedTargets_messageInput D setup separated served ⟨_, h⟩ _ frame rfl, goodCell_none])

/-- On a publicly separated setup a digest-branch Kraus operator of the signing read commutes
with the occupancy factor of the unreleased rows at every ledger: the message-digest cell it reads
is not one of them. -/
theorem commute_signBranchKraus_occupancyFactor (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (request : Message) (y : DigestBits) (served : List HashOutput) :
    Commute (signBranchKraus D setup.pk memo request y) ((1 : Matrix Unit Unit ℂ) ⊗ₖ
      AdaptiveFors.occupancyFactor (Y := DigestBits) (unreleasedRows D setup served)) :=
  commute_signBranchKraus_one_kronecker D setup.pk memo request y fun frame _ h _ => by
    refine commute_compressedBasisReadBlock_diagonal _ _ _ fun d d' hagree => ?_
    have hout := notMem_unreleasedRows_messageInput D setup separated served ⟨_, h⟩ _ frame rfl
    rw [AdaptiveFors.occupiedCount_congr _ fun x hx => hagree x fun he => hout (he ▸ hx)]

/-- A signing Kraus operator commutes with the projector onto `|φ₀⟩` at every cell. -/
theorem commute_signKraus_uniformAt (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (r : SigningResult) (z : D) :
    Commute (signKraus D setup memo request r)
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ uniformAt DigestBits z) :=
  commute_signKraus_of_signBranchKraus D setup memo request r fun y =>
    commute_signBranchKraus_uniformAt D setup.pk memo request y z

/-- On a publicly separated setup a signing Kraus operator commutes with the good projector of
the targets at every ledger. -/
theorem commute_signKraus_goodProjector (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (request : Message) (r : SigningResult) (served : List HashOutput) :
    Commute (signKraus D setup memo request r)
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ goodProjector (projectedTargets D setup served)) :=
  commute_signKraus_of_signBranchKraus D setup memo request r fun y =>
    commute_signBranchKraus_goodProjector D setup separated memo request y served

/-- On a publicly separated setup a signing Kraus operator commutes with the occupancy factor of
the unreleased rows at every ledger. -/
theorem commute_signKraus_occupancyFactor (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (request : Message) (r : SigningResult) (served : List HashOutput) :
    Commute (signKraus D setup memo request r) ((1 : Matrix Unit Unit ℂ) ⊗ₖ
      AdaptiveFors.occupancyFactor (Y := DigestBits) (unreleasedRows D setup served)) :=
  commute_signKraus_of_signBranchKraus D setup memo request r fun y =>
    commute_signBranchKraus_occupancyFactor D setup separated memo request y served

/-- The direct Kraus operator commutes with the projector onto `|φ₀⟩` at every cell. -/
theorem commute_projectedDirectKraus_uniformAt (setup : Setup) (served : List HashOutput)
    (z : D) :
    Commute (projectedDirectKraus D address setup served)
      ((1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ uniformAt DigestBits z) := by
  refine (AdditiveOracle.commute_overlayCompressedKraus_one_kronecker address _
    (commute_compressedOracle_uniformAt z)).mul_left ?_
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    (commute_goodProjector_uniformAt _ z).eq]

/-- Every Kraus operator of the projected reference intertwines the projector onto `|φ₀⟩` at every
cell. -/
theorem one_kronecker_uniformAt_mul_projectedKraus (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i)
    (z : D) :
    ((1 : Matrix ((referenceSpec X).Out i) ((referenceSpec X).Out i) ℂ) ⊗ₖ
        uniformAt DigestBits z) * projectedKraus D address setup memo served i r =
      projectedKraus D address setup memo served i r *
        ((1 : Matrix ((referenceSpec X).In i) ((referenceSpec X).In i) ℂ) ⊗ₖ
          uniformAt DigestBits z) := by
  cases i with
  | inl u => exact (commute_projectedDirectKraus_uniformAt D address setup served z).eq.symm
  | inr request => exact (commute_signKraus_uniformAt D setup memo request r z).eq.symm

/-! ## No component along `|φ₀⟩` -/

/-- The steps of the projected reference keep a zero component along `|φ₀⟩` at every cell:
every Kraus operator intertwines that projector. -/
theorem preservesZeroPotential_projectedSteps_uniformAt {L : LocalSig} (setup : Setup)
    (memo : Bytes → Digest) (z : D) :
    QuantumRuntime.PreservesZeroPotential (L := L) (D := QReg.of (Database D DigestBits))
      (fun _ _ h => h) (referenceLedger X) (projectedSteps D address setup memo)
      (fun _ : List HashOutput => uniformAt DigestBits z) where
  local_eq_zero := fun _ _ _ _ _ h => h
  step_eq_zero := fun h i r σ hσ h0 => by
    rw [projectedSteps_kraus]
    exact QuantumRuntime.potential_conj_eq_zero_of_mul_eq _ _ _
      (one_kronecker_uniformAt_mul_projectedKraus D address setup memo h i r z) hσ h0

open QuantumComp in
/-- **No component along `|φ₀⟩`.** Started from a state with no component along `|φ₀⟩` at a cell,
the projected reference reaches every arrival with no such component at that cell, against any
program and any selection of ports. -/
theorem potential_projectedPrefix_branch_uniformAt_eq_zero {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (select : (referenceSpec X).Port → Bool) (setup : Setup)
    (memo : Bytes → Digest) (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (rank : ℕ) (z : D) {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (hρ : ρ.PosSemidef) (h0 : QuantumRuntime.potential (uniformAt DigestBits z) ρ = 0)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) :
    QuantumRuntime.potential (uniformAt DigestBits z)
      ((projectedPrefix D address I select setup memo x served rank).branch a ρ) = 0 := by
  unfold projectedPrefix
  exact QuantumRuntime.potential_rankPrefix_branch_eq_zero (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of (Database D DigestBits)) I
    (SubState.basis Database.empty)
    (preservesZeroPotential_projectedSteps_uniformAt D address setup memo z) select x served rank
    hρ h0 a

open QuantumComp in
/-- The arrival states of the projected reference, started with no component along `|φ₀⟩` at a
cell, are annihilated by the projector onto `|φ₀⟩` at that cell. -/
theorem projectedPrefix_branch_mul_uniformAt_eq_zero {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (select : (referenceSpec X).Port → Bool) (setup : Setup)
    (memo : Bytes → Digest) (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (rank : ℕ) (z : D) {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (hρ : ρ.PosSemidef) (h0 : QuantumRuntime.potential (uniformAt DigestBits z) ρ = 0)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) :
    (projectedPrefix D address I select setup memo x served rank).branch a ρ *
      ((1 : Matrix a.input a.input ℂ) ⊗ₖ uniformAt DigestBits z) = 0 :=
  QuantumRuntime.mul_one_kronecker_eq_zero_of_potential_eq_zero _
    (isStarProjection_uniformAt z).isSelfAdjoint
    ((projectedPrefix D address I select setup memo x served rank).posSemidef_branch_apply a hρ)
    (potential_projectedPrefix_branch_uniformAt_eq_zero D address I select setup memo x served
      rank z hρ h0 a)

end SLHDSA.SHAKE128s.CanonicalOverlay
