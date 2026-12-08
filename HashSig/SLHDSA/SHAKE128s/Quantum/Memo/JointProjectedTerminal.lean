/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedAverage
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
public import VCVio.Quantum.Comp.HistoryEffectHybrid
public import VCVio.Quantum.Oracle.Compressed.Readout
import VCVio.Quantum.Foundations.Hybrid

/-!
# Terminal effects on the projected reference

A terminal measurement of the projected reference (`projectedSteps`) is charged leaf by leaf.

* **The FreshCoveredDigest terminal.** `freshCoveredFinish` is the mass of the terminal coverage
  call of a wire leaf on the compressed database, with the randomizers of the signing log. It is
  an effect mass, so it vanishes on the zero state (`freshCoveredFinish_zero`).
* **The final potential.** On a publicly separated setup, the history potential
  `projectedPotential` of the final states plus the release weights of the signing calls are at
  most the transition constant times the traces of the direct calls plus the release charges
  (`tsum_finalPotential_add_releaseWeight_le`).
* **Per key.** If the terminal effect of each leaf is dominated by a charge plus the target hits
  of `k` first reads of the decompressed database (`TargetRead`), its effect mass is at most the
  charges plus `((k ε T)^{1/2} + Ψ^{1/2})²`, with `ε = 2⁻¹ ^ 128`, `T` the incoming trace and `Ψ`
  the final potential (`projectedEffectMass_le`). The target reads are paid on the good subspace
  of the projected targets (`rpow_inv_two_trace_conj_readoutKraus_targetRead_le`), and the weight
  outside it by the final potential.
* **Averaged.** Over uniformly sampled graph cells and eligible memo slice keys, for stopped runs
  of a program making at most `q` direct calls, the release charges cancel against the release
  weights, and the final potential costs `transitionConstant * q`
  (`sum_projectedEffectMass_le`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime AdaptiveFors

variable (D : Finset Bytes)

/-! ## The FreshCoveredDigest terminal -/

/-- The terminal coverage call of a wire leaf, with the randomizers of its signing log. -/
noncomputable def loggedCoverageFinish (setup : Setup) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (served : List HashOutput) :
    QComp (qromSpec D DigestBits) U W Bool := by
  obtain ⟨hw, forge, log⟩ := y
  subst U
  exact terminalCoverageCall D W setup (loggedNonce log) served forge log

/-- The FreshCoveredDigest mass of a wire leaf on the compressed database: the trace of the
accepting branch of its terminal coverage call, which reads the forged message digest address with
the randomizers of the signing log. -/
@[expose]
noncomputable def freshCoveredFinish (setup : Setup) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (served : List HashOutput)
    (ρ : Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((compressedRuntime D DigestBits).run₂ .instruments
    (loggedCoverageFinish D setup U y served)).branch true ρ).trace.re)

/-- The FreshCoveredDigest mass vanishes on the zero state. -/
@[simp]
theorem freshCoveredFinish_zero (setup : Setup) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (served : List HashOutput) :
    freshCoveredFinish D setup U y served 0 = 0 := by
  simp [freshCoveredFinish]

/-- At a wire leaf, the FreshCoveredDigest mass is the accepting trace of the terminal coverage
call with the nonces of the signing log. -/
theorem freshCoveredFinish_mk (setup : Setup) {W : QReg} (forge : Game.Forgery)
    (log : Game.SigningLog) (served : List HashOutput)
    (ρ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ) :
    freshCoveredFinish D setup W ⟨rfl, (forge, log)⟩ served ρ =
      ENNReal.ofReal ((((compressedRuntime D DigestBits).run₂ .instruments
        (terminalCoverageCall D W setup (loggedNonce log) served forge log)).branch true
          ρ).trace.re) := by
  rw [freshCoveredFinish, loggedCoverageFinish]

variable {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-! ## The final potential -/

/-- The leaf states of a run of the projected reference from a ledger. -/
@[expose]
noncomputable def projectedHistoryRun (setup : Setup) (memo : Bytes → Digest) {L : LocalSig}
    (I : L.Interp) {Z : QReg → Type} {A : QReg} (x : QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) :
    DSubInstrument (A × Database D DigestBits) (List HashOutput × (Σ u, Z u))
      (fun b => b.2.1 × Database D DigestBits) :=
  runWithRuntimeHistory (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
    (referenceLedger X) (SubState.basis Database.empty)
    (projectedSteps D address setup memo) x served

open Classical in
/-- **The final potential of one key.** On a publicly separated setup, the history potential of
the final states of a run of the projected reference from the empty database, plus the release
weights of its signing calls, is at most the transition constant times the traces of the arrivals
of all direct ranks plus the release charges. The release terms stay on both sides: they cancel
only on average over the released graph cells. -/
theorem tsum_finalPotential_add_releaseWeight_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A) :
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    (∑' b, potential (projectedPotential D setup b.1)
        ((projectedHistoryRun D address setup memo I x served).branch b start.matrix)) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseWeight D X setup memo) x served
        start.matrix ≤
    ENNReal.ofReal transitionConstant * (∑' n, ∑' a, ENNReal.ofReal
        ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post start
          a).matrix.trace.re) +
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseCharge D X setup memo) x served
        start.matrix := by
  intro start
  have hstart : start.matrix.PosSemidef := start.posSemidef
  let Db := Database D DigestBits
  let Weight := List HashOutput → ∀ i : (referenceSpec X).Port,
    Matrix ((referenceSpec X).In i × Db) ((referenceSpec X).In i × Db) ℂ → ℝ≥0∞
  let arrivals := fun wt : Weight => historyArrivalWeight (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo) wt x served start.matrix
  let traceCharge : Weight := fun _ i σ => if referenceDirect X i then
    ENNReal.ofReal transitionConstant * potential (1 : Matrix Db Db ℂ) σ else 0
  have telescope := historyArrivalWeight_add_finalPotential_le (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
    (SubState.basis Database.empty) (projectedSteps D address setup memo)
    (projectedPotential D setup) (fun _ _ _ _ _ => le_rfl)
    (releaseWeight D X setup memo)
    (fun h i σ => directCharge D address setup h i σ + releaseCharge D X setup memo h i σ)
    (fun h i σ hσ => by
      simp only [projectedSteps_kraus]
      cases i with
      | inl u =>
        cases u
        simp only [releaseWeight_inl, releaseCharge_inl, projectedKraus_inl, referenceLedger_inl,
          add_zero, zero_add]
        change ∑' _ : Unit, _ ≤ _
        rw [tsum_fintype, Fintype.sum_unique]
        refine le_trans ?_ (potential_projectedDirectKraus_le D address setup h hσ)
        exact le_add_self
      | inr request =>
        simp only [projectedKraus_inr, directCharge_inr, zero_add]
        exact releaseWeight_add_potential_signKraus_le D setup separated memo request h hσ)
    x served hstart
  rw [historyArrivalWeight_add,
    show potential (projectedPotential D setup served) start.matrix = 0 from
      potential_projectedPotential_kronecker_single_empty D setup served initial.matrix,
    zero_add] at telescope
  have charge : arrivals (directCharge D address setup) ≤ arrivals traceCharge :=
    historyArrivalWeight_mono _ _ _ _ _ _ (fun h i σ hσ => by
      cases i with
      | inl u =>
        cases u
        simp only [referenceDirect_inl, ↓reduceIte, traceCharge, potential_one]
        exact directCharge_inl_le D address setup h hσ
      | inr request =>
        simp only [traceCharge, referenceDirect_inr, Bool.false_eq_true, ↓reduceIte,
          directCharge_inr, le_refl]) x served hstart
  have ranks : arrivals traceCharge = ENNReal.ofReal transitionConstant * ∑' n, ∑' a,
      ENNReal.ofReal ((projectedPrefix D address I (referenceDirect X) setup memo x served
        n).post start a).matrix.trace.re := by
    refine (tsum_rankPrefix_branchWeight_eq (spec := referenceSpec X)
      (H := List HashOutput) (D := QReg.of Db) I (fun _ _ h => h) (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address setup memo)
      (fun _ _ σ => ENNReal.ofReal transitionConstant * potential (1 : Matrix Db Db ℂ) σ)
      (referenceDirect X) (fun h i _ g hg hpos => by
        rw [potential_tsum _ hg hpos, ENNReal.tsum_mul_left]) x served hstart).symm.trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [DSubInstrument.branchWeight_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp only [potential_one, trace_callInput]
    rfl
  calc _ ≤ arrivals (directCharge D address setup) + arrivals (releaseCharge D X setup memo) := by
        rw [add_comm]
        exact telescope
    _ ≤ arrivals traceCharge + arrivals (releaseCharge D X setup memo) := add_le_add charge le_rfl
    _ = _ := by rw [ranks]

/-! ## The per-key terminal bound -/

/-- Every projected target set has density `2⁻¹ ^ 128`. -/
theorem card_projectedTargets_le (setup : Setup) (served : List HashOutput) (p : D)
    (t : Finset DigestBits) (ht : projectedTargets D setup served p = some t) :
    (t.card : ℝ) ≤ 2⁻¹ ^ 128 * Fintype.card DigestBits := by
  rw [projectedTargets, Option.map_eq_some_iff] at ht
  obtain ⟨target, -, rfl⟩ := ht
  have h := card_targetFiber_div target
  rw [div_eq_iff (by positivity)] at h
  exact h.le

private theorem rpow_inv_two_sq (y : ℝ≥0∞) : (y ^ (2⁻¹ : ℝ)) ^ 2 = y := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem sq_rpow_inv_two (y : ℝ≥0∞) : (y ^ 2) ^ (2⁻¹ : ℝ) = y := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

open Classical in
/-- **The terminal effect of one key.** Run a program against the projected reference. Suppose
the terminal effect `O b` of each leaf `b` is dominated, on its final state, by a charge plus the
target hits of `k` first reads of the decompressed database: `read b m` names the cell read for
the first time at rank `m`, determined by the other cells. Then the effect mass is at most the
charges plus `((k ε T)^{1/2} + Ψ^{1/2})²`, where `ε = 2⁻¹ ^ 128`, `T` is the incoming trace and `Ψ`
is the history potential `projectedPotential` of the final states. The target reads are paid on
the good subspace of the projected targets, and the weight outside it by the final potential. -/
theorem projectedEffectMass_le (setup : Setup) (memo : Bytes → Digest) {L : LocalSig}
    (I : L.Interp) {Z : QReg → Type} {A : QReg} (x : QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ} (hρ : ρ.PosSemidef)
    {Y : List HashOutput × (Σ u, Z u) → Type} [∀ b, Fintype (Y b)]
    (O : ∀ b : List HashOutput × (Σ u, Z u), Matrix (Y b) (b.2.1 × Database D DigestBits) ℂ)
    (charge : List HashOutput × (Σ u, Z u) → ℝ≥0∞) {ι : Type} [Fintype ι]
    (read : List HashOutput × (Σ u, Z u) → ι → Database D DigestBits → Option D)
    (off : ∀ b m f f' p, read b m f = some p → (∀ j, j ≠ p → f j = f' j) → read b m f' = some p)
    (dominate : ∀ b, ENNReal.ofReal (MatrixMap.conj (O b)
        ((projectedHistoryRun D address setup memo I x served).branch b ρ)).trace.re ≤
      charge b + ENNReal.ofReal (MatrixMap.conj ((1 : Matrix b.2.1 b.2.1 ℂ) ⊗ₖ
        readoutKraus (TargetRead (projectedTargets D setup b.1) (read b)))
        ((projectedHistoryRun D address setup memo I x served).branch b ρ)).trace.re) :
    QuantumComp.historyEffectMass (fun _ _ h => h) (referenceLedger X)
        (QReg.of (Database D DigestBits))
        (fun o _ => (I o).frame _)
        (fun i E e h => (QuantumRuntime.mk (QReg.of (Database D DigestBits))
          (SubState.basis Database.empty) (projectedSteps D address setup memo h)).queryStep i E e)
        O x served ρ ≤
      (∑' b, charge b) +
        ((ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
          (∑' b, potential (projectedPotential D setup b.1)
            ((projectedHistoryRun D address setup memo I x served).branch b ρ)) ^
              (2⁻¹ : ℝ)) ^ 2 := by
  classical
  set run := projectedHistoryRun D address setup memo I x served
  have hσ (b : List HashOutput × (Σ u, Z u)) : (run.branch b ρ).PosSemidef :=
    run.posSemidef_branch_apply b hρ
  set ε : ℝ := Fintype.card ι * 2⁻¹ ^ 128 with hεdef
  have hε : 0 ≤ ε := by positivity
  let t := fun b : List HashOutput × (Σ u, Z u) => ENNReal.ofReal (MatrixMap.conj
    ((1 : Matrix b.2.1 b.2.1 ℂ) ⊗ₖ
      readoutKraus (TargetRead (projectedTargets D setup b.1) (read b))) (run.branch b ρ)).trace.re
  let a := fun b : List HashOutput × (Σ u, Z u) => ENNReal.ofReal (ε * (run.branch b ρ).trace.re)
  let p := fun b : List HashOutput × (Σ u, Z u) =>
    potential (projectedPotential D setup b.1) (run.branch b ρ)
  have hleaf (b : List HashOutput × (Σ u, Z u)) :
      t b ^ (2⁻¹ : ℝ) ≤ a b ^ (2⁻¹ : ℝ) + p b ^ (2⁻¹ : ℝ) := by
    refine (rpow_inv_two_trace_conj_readoutKraus_targetRead_le (projectedTargets D setup b.1)
      (by positivity) (card_projectedTargets_le D setup b.1) (read b) (off b) (hσ b)).trans
      (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    have e : ENNReal.ofReal (MatrixMap.conj ((1 : Matrix b.2.1 b.2.1 ℂ) ⊗ₖ
        (1 - goodProjector (projectedTargets D setup b.1))) (run.branch b ρ)).trace.re =
        potential (1 - goodProjector (projectedTargets D setup b.1)) (run.branch b ρ) := by
      rw [potential, MatrixMap.amplifyLeft_conj]
    rw [e]
    change _ ≤ potential (projectedPotential D setup b.1) (run.branch b ρ)
    rw [potential_projectedPotential D setup b.1 (hσ b)]
    exact le_self_add
  have hsum : (∑' b, t b) ≤ ((∑' b, a b) ^ (2⁻¹ : ℝ) + (∑' b, p b) ^ (2⁻¹ : ℝ)) ^ 2 := by
    rw [← rpow_inv_two_sq (∑' b, t b)]
    exact pow_le_pow_left₀ zero_le (rpow_inv_two_tsum_le_of_le_add hleaf) 2
  have ha : (∑' b, a b) ≤ ENNReal.ofReal ε * ENNReal.ofReal ρ.trace.re := by
    simp only [a, ENNReal.ofReal_mul hε, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (run.isCPTNIFamily.tsum_ofReal_trace_re_le hρ) _
  rw [historyEffectMass_runtime_eq_tsum]
  calc _ ≤ ∑' b, (charge b + t b) := tsum_le_tsum fun b => dominate b
    _ = (∑' b, charge b) + ∑' b, t b := tsum_add
    _ ≤ _ := add_le_add le_rfl (hsum.trans (pow_le_pow_left₀ zero_le
        (add_le_add (ENNReal.rpow_le_rpow ha (by norm_num)) le_rfl) 2))

/-! ## The averaged terminal bound -/

open Classical in
/-- **The averaged final potential.** Over uniformly sampled graph cells and eligible memo slice
keys, the history potential `projectedPotential` of the final states of the stopped runs of a
program making at most `q` direct calls is at most `transitionConstant * q`: per key it is paid by
the transition charges and the release charges (`tsum_finalPotential_add_releaseWeight_le`), and
on average over the cells the release charges are at most the release weights. -/
theorem sum_finalPotential_average_le (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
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
    (∑' ck, keyWeight ck * ∑' b, potential (projectedPotential D (setup ck.1) b.1)
        ((projectedHistoryRun D address (setup ck.1) memo I (cut ck) served).branch b
          start.matrix)) ≤
      ENNReal.ofReal transitionConstant * q := by
  classical
  intro setup keyWeight start cut
  let Ψ := fun ck : Cells × Digest => ∑' b, potential (projectedPotential D (setup ck.1) b.1)
    ((projectedHistoryRun D address (setup ck.1) memo I (cut ck) served).branch b start.matrix)
  let T := fun ck : Cells × Digest => ∑' n, ∑' a, ENNReal.ofReal
    ((projectedPrefix D address I (referenceDirect X) (setup ck.1) memo (cut ck) served n).post
      start a).matrix.trace.re
  let W := fun ck : Cells × Digest => historyArrivalWeight (D := QReg.of (Database D DigestBits))
    I (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
    (projectedSteps D address (setup ck.1) memo) (releaseWeight D X (setup ck.1) memo) (cut ck)
    served start.matrix
  let C := fun ck : Cells × Digest => historyArrivalWeight (D := QReg.of (Database D DigestBits))
    I (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
    (projectedSteps D address (setup ck.1) memo) (releaseCharge D X (setup ck.1) memo) (cut ck)
    served start.matrix
  let B := fun ck : Cells × Digest => ENNReal.ofReal transitionConstant * T ck
  let sep := fun c : Cells => ¬ HashSeparation.Possible (seed, (setup c).pk.root)
  have hT (ck : Cells × Digest) : T ck ≤ q :=
    tsum_tsum_ofReal_trace_projectedPrefix_post_le D address (setup ck.1) memo I (cut ck) served
      start ((cap _).stopBeforeQuery _ _ (stop ck.2) served)
  have hstep (c : Cells) (k : Digest) (hs : sep c) : Ψ (c, k) + W (c, k) ≤ B (c, k) + C (c, k) :=
    tsum_finalPotential_add_releaseWeight_le D address (setup c) hs memo I (cut (c, k)) served
      initial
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
          simp only [T, projectedPrefix, DSubInstrument.matrix_post, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_right (hT _) _
  -- on average over the cells, the release charges are at most the release weights
  have hcanc (k : Digest) : ∑ c, (if sep c then C (c, k) else 0) ≤
      ∑ c, (if sep c then W (c, k) else 0) :=
    sum_releaseCharge_le_sum_releaseWeight D address seed seed padding memo I
      (fun pk => (x pk).stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop k) served)
      served initial sep fun c h i v hi => not_congr (possible_redraw_iff (setup c) h i v hi)
  have hite (c : Cells) (a b : ℝ≥0∞) :
      (if sep c then a + b else 0) = (if sep c then a else 0) + (if sep c then b else 0) := by
    split_ifs <;> simp
  -- per key, the eligible potentials are at most the transition charges
  have hkey (k : Digest) :
      ∑ c, (if eligible c k then Ψ (c, k) else 0) ≤ ∑ c, B (c, k) := by
    by_cases hk : k = seed
    · rw [Finset.sum_eq_zero fun c _ => ite_eq_right fun h => (good c k h).1 hk]
      exact zero_le
    have h1 : ∑ c, (if eligible c k then Ψ (c, k) else 0) ≤
        ∑ c, (if sep c then Ψ (c, k) else 0) :=
      Finset.sum_le_sum fun c _ => by
        by_cases he : eligible c k
        · rw [ite_eq_left he, ite_eq_left (show sep c from (good c k he).2)]
        · rw [ite_eq_right he]
          exact zero_le
    have h2 : (∑ c, (if sep c then Ψ (c, k) else 0)) + ∑ c, (if sep c then W (c, k) else 0) ≤
        (∑ c, (if sep c then B (c, k) else 0)) + ∑ c, (if sep c then W (c, k) else 0) := by
      calc _ = ∑ c, (if sep c then Ψ (c, k) + W (c, k) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => (hite c _ _).symm
        _ ≤ ∑ c, (if sep c then B (c, k) + C (c, k) else 0) :=
            Finset.sum_le_sum fun c _ => by
              split_ifs with hs
              · exact hstep c k hs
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
  let Nc := (Fintype.card Cells : ℝ≥0∞)⁻¹
  let Nd := (Fintype.card Digest : ℝ≥0∞)⁻¹
  have hone : Nc * Nd * ∑ _k : Digest, ∑ _c : Cells, (1 : ℝ≥0∞) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nc, Nd]
    calc _ = ((Fintype.card Cells : ℝ≥0∞)⁻¹ * Fintype.card Cells) *
          ((Fintype.card Digest : ℝ≥0∞)⁻¹ * Fintype.card Digest) := by ring
      _ = 1 := by
          rw [ENNReal.inv_mul_cancel (by simp) (by simp),
            ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  calc _ = Nc * Nd * ∑ k, ∑ c, (if eligible c k then Ψ (c, k) else 0) := by
        rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [keyWeight]
        split_ifs
        · rfl
        · simp only [zero_mul, mul_zero]
    _ ≤ Nc * Nd * ∑ k, ∑ c, B (c, k) := mul_le_mul_right (Finset.sum_le_sum fun k _ => hkey k) _
    _ ≤ Nc * Nd * ∑ _k : Digest, ∑ _c : Cells, ENNReal.ofReal transitionConstant * q :=
        mul_le_mul_right (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun c _ =>
          mul_le_mul_right (hT (c, k)) _) _
    _ = ENNReal.ofReal transitionConstant * q *
          (Nc * Nd * ∑ _k : Digest, ∑ _c : Cells, (1 : ℝ≥0∞)) := by
        rw [show (∑ _k : Digest, ∑ _c : Cells, ENNReal.ofReal transitionConstant * (q : ℝ≥0∞)) =
          ENNReal.ofReal transitionConstant * q * ∑ _k : Digest, ∑ _c : Cells, (1 : ℝ≥0∞) by
            simp only [Finset.mul_sum, mul_one]]
        ring
    _ = _ := by rw [hone, mul_one]

open Classical in
/-- **The averaged terminal effect.** Over uniformly sampled graph cells and eligible memo slice
keys, consider the stopped runs of a program making at most `q` direct calls against the projected
reference. Suppose the terminal effect of each leaf is dominated, on its final state, by a charge
plus the target hits of `k` first reads of the decompressed database (as in
`projectedEffectMass_le`). Then the averaged effect mass is at most the averaged charges plus
`((k ε)^{1/2} + (transitionConstant * q)^{1/2})²` with `ε = 2⁻¹ ^ 128`. -/
theorem sum_projectedEffectMass_le (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState A) (q : ℕ)
    (cap : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) (eligible : Cells → Digest → Prop)
    (good : ∀ c k, eligible c k → (⟨k, seed, (c, padding)⟩ : Setup).Good)
    {Y : Cells × Digest → List HashOutput × (Σ u, Z u ⊕ Unit) → Type}
    [∀ ck b, Fintype (Y ck b)]
    (O : ∀ ck (b : List HashOutput × (Σ u, Z u ⊕ Unit)),
      Matrix (Y ck b) (b.2.1 × Database D DigestBits) ℂ)
    (charge : Cells × Digest → List HashOutput × (Σ u, Z u ⊕ Unit) → ℝ≥0∞)
    {ι : Type} [Fintype ι]
    (read : Cells × Digest → List HashOutput × (Σ u, Z u ⊕ Unit) → ι →
      Database D DigestBits → Option D)
    (off : ∀ ck b m f f' p, read ck b m f = some p → (∀ j, j ≠ p → f j = f' j) →
      read ck b m f' = some p)
    (dominate : ∀ (ck : Cells × Digest) b,
      ENNReal.ofReal (MatrixMap.conj (O ck b)
        ((projectedHistoryRun D address ⟨seed, seed, (ck.1, padding)⟩ memo I
          ((x (⟨seed, seed, (ck.1, padding)⟩ : Setup).pk).stopBeforeQuery (fun _ _ h => h)
            (referenceLedger X) (stop ck.2) served) served).branch b
          (initial.prod (SubState.basis Database.empty)).matrix)).trace.re ≤
      charge ck b + ENNReal.ofReal (MatrixMap.conj ((1 : Matrix b.2.1 b.2.1 ℂ) ⊗ₖ
        readoutKraus (TargetRead (projectedTargets D ⟨seed, seed, (ck.1, padding)⟩ b.1)
          (read ck b)))
        ((projectedHistoryRun D address ⟨seed, seed, (ck.1, padding)⟩ memo I
          ((x (⟨seed, seed, (ck.1, padding)⟩ : Setup).pk).stopBeforeQuery (fun _ _ h => h)
            (referenceLedger X) (stop ck.2) served) served).branch b
          (initial.prod (SubState.basis Database.empty)).matrix)).trace.re) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    (∑' ck, keyWeight ck * QuantumComp.historyEffectMass (fun _ _ h => h) (referenceLedger X)
        (QReg.of (Database D DigestBits)) (fun o _ => (I o).frame _)
        (fun i E e h => (QuantumRuntime.mk (QReg.of (Database D DigestBits))
          (SubState.basis Database.empty)
          (projectedSteps D address (setup ck.1) memo h)).queryStep i E e)
        (O ck) (cut ck) served start.matrix) ≤
      (∑' ck, keyWeight ck * ∑' b, charge ck b) +
        (ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) ^ (2⁻¹ : ℝ) +
          (ENNReal.ofReal transitionConstant * q) ^ (2⁻¹ : ℝ)) ^ 2 := by
  classical
  intro setup keyWeight start cut
  let a := fun _ck : Cells × Digest =>
    ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) * ENNReal.ofReal start.matrix.trace.re
  let Ψ := fun ck : Cells × Digest => ∑' b, potential (projectedPotential D (setup ck.1) b.1)
    ((projectedHistoryRun D address (setup ck.1) memo I (cut ck) served).branch b start.matrix)
  let S := fun ck : Cells × Digest => (a ck ^ (2⁻¹ : ℝ) + Ψ ck ^ (2⁻¹ : ℝ)) ^ 2
  have hkeySum : (∑' ck, keyWeight ck) ≤ 1 := by
    rw [tsum_fintype]
    calc _ ≤ ∑ _ck : Cells × Digest,
          (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun ck _ => by
            simp only [keyWeight]
            split_ifs
            · exact le_rfl
            · exact zero_le
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
            mul_mul_mul_comm, ENNReal.mul_inv_cancel (by simp) (by simp),
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hper (ck : Cells × Digest) :
      QuantumComp.historyEffectMass (fun _ _ h => h) (referenceLedger X)
        (QReg.of (Database D DigestBits)) (fun o _ => (I o).frame _)
        (fun i E e h => (QuantumRuntime.mk (QReg.of (Database D DigestBits))
          (SubState.basis Database.empty)
          (projectedSteps D address (setup ck.1) memo h)).queryStep i E e)
        (O ck) (cut ck) served start.matrix ≤ (∑' b, charge ck b) + S ck :=
    projectedEffectMass_le D address (setup ck.1) memo I (cut ck) served start.posSemidef
      (O ck) (charge ck) (read ck) (off ck) (dominate ck)
  have hS : (∑' ck, keyWeight ck * S ck) ^ (2⁻¹ : ℝ) ≤
      (∑' ck, keyWeight ck * a ck) ^ (2⁻¹ : ℝ) + (∑' ck, keyWeight ck * Ψ ck) ^ (2⁻¹ : ℝ) :=
    rpow_inv_two_tsum_mul_le_of_le_add keyWeight S a Ψ fun ck => by
      rw [sq_rpow_inv_two]
  have ha : (∑' ck, keyWeight ck * a ck) ≤ ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) := by
    have h1 : ∀ ck, a ck ≤ ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) := fun ck =>
      mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 start.trace_re_le_one)
    calc _ ≤ ∑' ck, keyWeight ck * ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) :=
          tsum_le_tsum fun ck => mul_le_mul_right (h1 ck) _
      _ = (∑' ck, keyWeight ck) * ENNReal.ofReal (Fintype.card ι * 2⁻¹ ^ 128) :=
          ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_of_le_one_left zero_le hkeySum
  have hΨ : (∑' ck, keyWeight ck * Ψ ck) ≤ ENNReal.ofReal transitionConstant * q :=
    sum_finalPotential_average_le D address memo seed padding I x stop served initial q cap
      eligible good
  calc _ ≤ ∑' ck, keyWeight ck * ((∑' b, charge ck b) + S ck) :=
        tsum_le_tsum fun ck => mul_le_mul_right (hper ck) _
    _ = (∑' ck, keyWeight ck * ∑' b, charge ck b) + ∑' ck, keyWeight ck * S ck := by
        simp only [mul_add]
        exact tsum_add
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        rw [← rpow_inv_two_sq (∑' ck, keyWeight ck * S ck)]
        refine pow_le_pow_left₀ zero_le (hS.trans (add_le_add ?_ ?_)) 2
        · exact ENNReal.rpow_le_rpow ha (by norm_num)
        · exact ENNReal.rpow_le_rpow hΨ (by norm_num)

end SLHDSA.SHAKE128s.CanonicalOverlay
