/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedTerminal
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.AverageHybrid
public import VCVio.Quantum.Comp.StopBeforeQueryWeight
public import VCVio.Quantum.Oracle.Compressed.ReadoutDiagonal

/-!
# Leaf charges of the projected terminal

The terminal effect of the stopped projected reference is charged leaf by leaf
(`projectedEffectMass_le`). Three of the charges are averaged here over uniformly sampled graph
cells and eligible memo slice keys.

* **Verifier hits.** A leaf is charged the weight of the decompressed databases `f` whose
  full-table verifier log, for the verifier table `base k f`, matches an unopened cell
  (`verifierHitReadout`, the trace of a readout). A leaf state does not depend on coordinates
  still unavailable at its ledger (`projectedHistoryRun_branch_redraw`), so neither do its
  database weights (`readoutDiag`), and the tables do not depend on the cells. Each of the
  `Bridge.verifierCap` log positions matches an unopened cell with probability at most
  `2⁻¹²⁸` over the cells (`expect_verifierHit_le`, `expect_projectedVerifierHitMass_le`,
  `sum_projectedHitCharge_le`).
* **Stopping and the key guess.** A stopped leaf, or an ordinary leaf that names the key, is
  charged its trace. Each signing call stops at most one key, and the key is uniform and
  independent of the unstopped run, so the charge is at most `(s + 1) 2⁻¹²⁸` for `s` signing calls
  (`sum_stopKeyCharge_le`).
* **FreshCoveredDigest.** An ordinary leaf is charged its `freshCoveredFinish` mass. The stopped
  run carries at most the mass of the unstopped one (`branchWeight_unstoppedWeight_le`), which
  does not depend on the key; eligible keys exist only on publicly separated cells
  (`sum_fcCharge_le`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

open ProbabilityTheory.UniformTable

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime AdaptiveFors

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-! ## Redrawing unavailable coordinates -/

/-- Each coordinate still unavailable at the ledger of a leaf can be redrawn without changing the
leaf state of the projected reference. -/
theorem projectedHistoryRun_branch_redraw (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (b : List HashOutput × (Σ u, Z u)) (i : Node) (v : Digest) (hi : ¬ available setup b.1 i) :
    (projectedHistoryRun D address (redraw setup i v) memo I (x (redraw setup i v).pk)
      served).branch b =
    (projectedHistoryRun D address setup memo I (x setup.pk) served).branch b := by
  rw [pk_redraw setup b.1 i v hi]
  unfold projectedHistoryRun
  rw [runWithRuntimeHistory_eq, runWithRuntimeHistory_eq]
  refine QuantumComp.runWithHistory_branch_eq_of_hidden _ _ _ _ _ _ _
    (fun h => ¬ available setup h i) (fun _ _ _ h => h)
    (fun k r h hj ha => hj (referenceLedger_available X setup i k r h ha))
    (fun _ _ _ _ => rfl) ?_ _ _ _ hi
  intro B k E e r h hr
  apply LinearMap.ext
  intro M
  rw [QuantumRuntime.queryStep_branch_apply, QuantumRuntime.queryStep_branch_apply,
    DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
  erw [projectedSteps_branch_redraw D address setup memo h i v k r hr]

/-! ## Verifier hits -/

open Classical in
/-- **Verifier hits against a fixed table.** For a table `base` that does not depend on the cells
and a nonnegative weight unchanged by redrawing a cell unavailable at `log`, the weight carried by
the cells whose full-table verifier log matches an unopened cell is, on average, at most
`Bridge.verifierCap` times the average weight divided by `2 ^ 128`. -/
theorem expect_verifierHit_le (base : Bytes → HashOutput) (prf publicSeed : Digest)
    (padding : Padding) (log : List HashOutput) (forgery : Game.Forgery) (u : Cells → ℝ)
    (hu : ∀ s, 0 ≤ u s)
    (redraw_u : ∀ s i v, ¬ available (⟨prf, publicSeed, (s, padding)⟩ : Setup) log i →
      u (Function.update s i v) = u s) :
    (𝔼 s : Cells, if VerifierHit base ⟨prf, publicSeed, (s, padding)⟩ log forgery then u s
      else 0) ≤ (Bridge.verifierCap : ℝ) * ((𝔼 s, u s) / 2 ^ 128) := by
  let setup := fun s : Cells => (⟨prf, publicSeed, (s, padding)⟩ : Setup)
  have hslot (j : Fin Bridge.verifierCap) :
      (𝔼 s, if UnopenedMatch (opened (setup s) log) s
        (verifierGuess base (setup s) log forgery j) then u s else 0) ≤
          (𝔼 s, u s) / Fintype.card Digest := by
    apply expect_unopenedClaim_le _ _ _ hu
    · intro s i t hi off
      let v := t i
      rw [show t = Function.update s i v from Function.eq_update_iff.mpr ⟨rfl, off⟩]
      rw [show setup (Function.update s i v) = redraw (setup s) i v from
        (redraw_mk ..).symm]
      exact verifierGuess_redraw base (setup s) log forgery j i v
        (fun ha => hi ((mem_opened ..).2 ha))
    · intro s i _ t _ hi off
      let v := t i
      rw [show t = Function.update s i v from Function.eq_update_iff.mpr ⟨rfl, off⟩]
      exact redraw_u s i v (fun ha => hi ((mem_opened ..).2 ha))
  let term := fun s (j : Fin Bridge.verifierCap) =>
    if UnopenedMatch (opened (setup s) log) s
      (verifierGuess base (setup s) log forgery j) then u s else 0
  have hle (s : Cells) : (if VerifierHit base (setup s) log forgery then u s else 0) ≤
      ∑ j, term s j := by
    split_ifs with h
    · obtain ⟨j, hj⟩ := (verifierHit_iff_verifierGuess base (setup s) log forgery).mp h
      change UnopenedMatch (opened (setup s) log) s
        (verifierGuess base (setup s) log forgery j) at hj
      exact (show u s = term s j by simp [term, hj]).le.trans
        (Finset.single_le_sum (f := term s) (fun _ _ => ite_nonneg (hu s) le_rfl)
          (Finset.mem_univ j))
    · exact Finset.sum_nonneg fun _ _ => ite_nonneg (hu s) le_rfl
  refine (Finset.expect_le_expect (fun s _ => hle s)).trans ?_
  rw [Finset.expect_sum_comm]
  have hc : Fintype.card Digest = 2 ^ 128 := Fintype.card_bitVec _
  simpa only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hc, Nat.cast_pow, Nat.cast_ofNat] using Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin Bridge.verifierCap))) (fun j _ => hslot j)

open Classical in
/-- The weight of a leaf state on the decompressed databases `f` whose full-table verifier log,
for the table `base f`, matches an unopened cell. -/
@[expose]
noncomputable def verifierHitReadout (base : Database D DigestBits → Bytes → HashOutput)
    (setup : Setup) (log : List HashOutput) (forgery : Game.Forgery) {U : QReg}
    (σ : Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ) : ℝ :=
  (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
    readoutKraus (fun f => VerifierHit (base f) setup log forgery)) σ).trace.re

open Classical in
/-- The verifier-hit readout weight is the weight of the decompressed databases that hit. -/
theorem verifierHitReadout_eq_sum (base : Database D DigestBits → Bytes → HashOutput)
    (setup : Setup) (log : List HashOutput) (forgery : Game.Forgery) {U : QReg}
    (σ : Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ) :
    verifierHitReadout D base setup log forgery σ =
      ∑ f, if VerifierHit (base f) setup log forgery then readoutDiag σ f else 0 :=
  re_trace_conj_readoutKraus_eq_sum _ σ

/-- The verifier-hit readout weight of a positive semidefinite state is nonnegative. -/
theorem verifierHitReadout_nonneg (base : Database D DigestBits → Bytes → HashOutput)
    (setup : Setup) (log : List HashOutput) (forgery : Game.Forgery) {U : QReg}
    {σ : Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ}
    (hσ : σ.PosSemidef) : 0 ≤ verifierHitReadout D base setup log forgery σ := by
  classical
  rw [verifierHitReadout_eq_sum]
  exact Finset.sum_nonneg fun f _ => ite_nonneg (readoutDiag_nonneg hσ f) le_rfl

/-- The verifier-hit readout weight of a positive semidefinite state is at most its trace. -/
theorem verifierHitReadout_le_trace (base : Database D DigestBits → Bytes → HashOutput)
    (setup : Setup) (log : List HashOutput) (forgery : Game.Forgery) {U : QReg}
    {σ : Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ}
    (hσ : σ.PosSemidef) : verifierHitReadout D base setup log forgery σ ≤ σ.trace.re := by
  classical
  rw [verifierHitReadout_eq_sum, ← sum_readoutDiag σ]
  exact Finset.sum_le_sum fun f _ => by
    split_ifs
    · exact le_rfl
    · exact readoutDiag_nonneg hσ f

/-- The verifier-hit readout weight of the leaves of a run of the projected reference. -/
@[expose]
noncomputable def projectedVerifierHitMass (base : Database D DigestBits → Bytes → HashOutput)
    (setup : Setup) (memo : Bytes → Digest) {L : LocalSig} (I : L.Interp) {Z : QReg → Type}
    {A : QReg} (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (initial : SubState (A × Database D DigestBits)) (forge : (Σ u, Z u) → Game.Forgery) : ℝ :=
  ∑' b : List HashOutput × (Σ u, Z u), verifierHitReadout D base setup b.1 (forge b.2)
    ((projectedHistoryRun D address setup memo I x served).branch b initial.matrix)

/-- **Verifier hits on the projected reference.** For tables `base f` that depend on the
decompressed database `f` but not on the cells, the verifier-hit readout weight of the projected
reference, averaged over the cells, is at most `Bridge.verifierCap` times the incoming trace
divided by `2 ^ 128`. -/
theorem expect_projectedVerifierHitMass_le (base : Database D DigestBits → Bytes → HashOutput)
    (memo : Bytes → Digest) (prf publicSeed : Digest) (padding : Padding) {L : LocalSig}
    (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (initial : SubState (A × Database D DigestBits)) (forge : (Σ u, Z u) → Game.Forgery) :
    (𝔼 s : Cells, projectedVerifierHitMass D address base ⟨prf, publicSeed, (s, padding)⟩ memo I
      (x (⟨prf, publicSeed, (s, padding)⟩ : Setup).pk) served initial forge) ≤
      (Bridge.verifierCap : ℝ) * (initial.matrix.trace.re / 2 ^ 128) := by
  classical
  let setup := fun s : Cells => (⟨prf, publicSeed, (s, padding)⟩ : Setup)
  let runAt := fun s => projectedHistoryRun D address (setup s) memo I (x (setup s).pk) served
  let σ := fun s (b : List HashOutput × (Σ u, Z u)) => (runAt s).branch b initial.matrix
  have hσ (s : Cells) (b) : (σ s b).PosSemidef :=
    (runAt s).posSemidef_branch_apply b initial.posSemidef
  let hit := fun s (b : List HashOutput × (Σ u, Z u)) =>
    verifierHitReadout D base (setup s) b.1 (forge b.2) (σ s b)
  have hsum (s : Cells) : Summable (hit s) :=
    Summable.of_nonneg_of_le (fun b => verifierHitReadout_nonneg D _ _ _ _ (hσ s b))
      (fun b => verifierHitReadout_le_trace D _ _ _ _ (hσ s b))
      ((runAt s).isCPTNIFamily.summable_trace_re_apply initial.posSemidef)
  have hbranch (b : List HashOutput × (Σ u, Z u)) :
      (𝔼 s, hit s b) ≤ (Bridge.verifierCap : ℝ) * ((𝔼 s, (σ s b).trace.re) / 2 ^ 128) := by
    simp only [hit, verifierHitReadout_eq_sum]
    rw [Finset.expect_sum_comm]
    calc _ ≤ ∑ f, (Bridge.verifierCap : ℝ) * ((𝔼 s, readoutDiag (σ s b) f) / 2 ^ 128) :=
          Finset.sum_le_sum fun f _ => expect_verifierHit_le (base f) prf publicSeed padding
            b.1 (forge b.2) (fun s => readoutDiag (σ s b) f)
            (fun s => readoutDiag_nonneg (hσ s b) f)
            (fun s i v hi => by
              simp only [σ, runAt]
              rw [show setup (Function.update s i v) = redraw (setup s) i v from
                (redraw_mk ..).symm, projectedHistoryRun_branch_redraw D address (setup s) memo I
                  x served b i v hi])
      _ = _ := by
          rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.expect_sum_comm]
          simp only [sum_readoutDiag]
  apply HiddenRelease.expect_tsum_le_of_finset hit hsum
  intro F
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun b _ => hbranch b)).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.expect_sum_comm]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.expect_le Finset.univ_nonempty (fun s _ => (runAt s).sum_trace_re_le F
      initial.posSemidef)) (by positivity)) (by positivity)

/-! ## Key averages -/

open Classical in
private theorem tsum_keyWeight_mul_le (eligible : Cells → Digest → Prop)
    (F : Cells × Digest → ℝ≥0∞) :
    (∑' ck, (if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0) * F ck) ≤
      ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ * F (c, k) := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  split_ifs
  · exact le_rfl
  · rw [zero_mul]
    exact zero_le

private theorem sum_inv_card_mul_le {K : Type*} [Fintype K] [Nonempty K] (F : K → ℝ≥0∞)
    (B : ℝ≥0∞) (h : ∀ k, F k ≤ B) : ∑ k, (Fintype.card K : ℝ≥0∞)⁻¹ * F k ≤ B := by
  calc _ ≤ ∑ _k : K, (Fintype.card K : ℝ≥0∞)⁻¹ * B :=
        Finset.sum_le_sum fun k _ => mul_le_mul_right (h k) _
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

open Classical in
/-- **The averaged verifier-hit charge.** Let the verifier tables `base k f` depend on the memo
slice key `k` and the decompressed database `f`, but not on the cells. Over uniformly sampled
graph cells and eligible keys, the verifier-hit readout weight of the leaves of the stopped runs of
the projected reference is at most `Bridge.verifierCap / 2 ^ 128`. -/
theorem sum_projectedHitCharge_le (base : Digest → Database D DigestBits → Bytes → HashOutput)
    (memo : Bytes → Digest) (seed : Digest) (padding : Padding) {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState A) (eligible : Cells → Digest → Prop)
    (forge : (Σ u, Z u ⊕ Unit) → Game.Forgery) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    (∑' ck, keyWeight ck * ∑' b, ENNReal.ofReal (verifierHitReadout D (base ck.2) (setup ck.1)
        b.1 (forge b.2) ((projectedHistoryRun D address (setup ck.1) memo I (cut ck)
          served).branch b start.matrix))) ≤
        ENNReal.ofReal ((Bridge.verifierCap : ℝ) / 2 ^ 128) := by
  classical
  intro setup keyWeight start cut
  let V := fun (c : Cells) (k : Digest) => projectedVerifierHitMass D address (base k) (setup c)
    memo I (cut (c, k)) served start forge
  have hV (c : Cells) (k : Digest) :
      (∑' b, ENNReal.ofReal (verifierHitReadout D (base k) (setup c) b.1 (forge b.2)
        ((projectedHistoryRun D address (setup c) memo I (cut (c, k)) served).branch b
          start.matrix))) = ENNReal.ofReal (V c k) := by
    let run := projectedHistoryRun D address (setup c) memo I (cut (c, k)) served
    have hσ (b : List HashOutput × (Σ u, Z u ⊕ Unit)) :
        (run.branch b start.matrix).PosSemidef :=
      run.posSemidef_branch_apply b start.posSemidef
    have hsum : Summable fun b : List HashOutput × (Σ u, Z u ⊕ Unit) =>
        verifierHitReadout D (base k) (setup c) b.1 (forge b.2) (run.branch b start.matrix) :=
      Summable.of_nonneg_of_le (fun b => verifierHitReadout_nonneg D _ _ _ _ (hσ b))
        (fun b => verifierHitReadout_le_trace D _ _ _ _ (hσ b))
        (run.isCPTNIFamily.summable_trace_re_apply start.posSemidef)
    exact (ENNReal.ofReal_tsum_of_nonneg (fun b => verifierHitReadout_nonneg D _ _ _ _ (hσ b))
      hsum).symm
  have hk (k : Digest) :
      ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * ENNReal.ofReal (V c k) ≤
        ENNReal.ofReal ((Bridge.verifierCap : ℝ) / 2 ^ 128) := by
    have hnn (c : Cells) : 0 ≤ V c k := tsum_nonneg fun b =>
      verifierHitReadout_nonneg D _ _ _ _ ((projectedHistoryRun D address (setup c) memo I
        (cut (c, k)) served).posSemidef_branch_apply b start.posSemidef)
    rw [← ofReal_expect_eq_sum_mul _ hnn]
    refine ENNReal.ofReal_le_ofReal ((expect_projectedVerifierHitMass_le D address (base k) memo
      seed seed padding I (fun pk => (x pk).stopBeforeQuery (fun _ _ h => h)
        (referenceLedger X) (stop k) served) served start forge).trans ?_)
    have ht := start.trace_re_le_one
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) ht) this.le
  calc _ ≤ ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (V c k) := by
        refine (tsum_keyWeight_mul_le eligible _).trans_eq ?_
        simp only [hV]
    _ = ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ *
        ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * ENNReal.ofReal (V c k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    _ ≤ _ := sum_inv_card_mul_le _ _ hk

/-! ## Stopping and the key guess -/

open Classical in
/-- **The averaged stop and key-guess charge.** Let the run stop before a call that tests the
key, where each call tests at most one key (`locateCall`) and only selected calls test any, and a
program makes at most `s` selected calls. Over uniformly sampled graph cells and eligible memo slice
keys, the stopped leaves and the ordinary leaves whose output names the key (`locate`) carry at
most `(s + 1) / 2 ^ 128`. -/
theorem sum_stopKeyCharge_le (memo : Bytes → Digest) (seed : Digest) (padding : Padding)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (selected : (referenceSpec X).Port → Bool)
    (locateCall : (referenceSpec X).Port → List HashOutput → Option Digest)
    (selected_of_locate : ∀ i h k, locateCall i h = some k → selected i = true)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (stop_eq : ∀ k i h, stop k i h = decide (locateCall i h = some k))
    (locate : List HashOutput × (Σ u, Z u) → Option Digest)
    (served : List HashOutput) (initial : SubState A) (s : ℕ)
    (bound : ∀ pk, (x pk).IsQueryChargeBound (fun i => (selected i).toNat) s)
    (eligible : Cells → Digest → Prop) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    (∑' ck, keyWeight ck * ∑' b,
        if QuantumComp.acceptStopped (fun b => decide (locate b = some ck.2)) b then
          ENNReal.ofReal ((projectedHistoryRun D address (setup ck.1) memo I (cut ck)
            served).branch b start.matrix).trace.re else 0) ≤
      ENNReal.ofReal (((s : ℝ) + 1) / 2 ^ 128) := by
  classical
  intro setup keyWeight start cut
  let Db := QReg.of (Database D DigestBits)
  let M := fun (c : Cells) {Y : QReg → Type} (accept : List HashOutput × (Σ u, Y u) → Bool)
      (y : QuantumComp L (referenceSpec X) Y A) =>
    QuantumComp.historyEventMass (fun _ _ h => h) (referenceLedger X) Db
      (fun o _ => (I o).frame _)
      (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
        (projectedSteps D address (setup c) memo h)).queryStep i E e) accept y served start.matrix
  let guess := fun (k : Digest) (b : List HashOutput × (Σ u, Z u)) => decide (locate b = some k)
  have hM (c : Cells) (k : Digest) :
      (∑' b, if QuantumComp.acceptStopped (guess k) b then
          ENNReal.ofReal ((projectedHistoryRun D address (setup c) memo I (cut (c, k))
            served).branch b start.matrix).trace.re else 0) =
        M c (QuantumComp.acceptStopped (guess k)) (cut (c, k)) := by
    simp only [M, QuantumComp.historyEventMass_eq_branchWeight,
      DSubInstrument.branchWeight_eq_tsum, projectedHistoryRun, runWithRuntimeHistory_eq]
    rfl
  have hstop (k : Digest) : stop k = fun i h => decide (locateCall i h = some k) := by
    funext i h
    exact stop_eq k i h
  have hc (c : Cells) :
      ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ * M c (QuantumComp.acceptStopped (guess k))
        (cut (c, k)) ≤ ENNReal.ofReal (((s : ℝ) + 1) / 2 ^ 128) := by
    have hsplit (k : Digest) : M c (QuantumComp.acceptStopped (guess k)) (cut (c, k)) ≤
        QuantumComp.stopMass (fun _ _ h => h) (referenceLedger X)
          (fun i h => decide (locateCall i h = some k)) Db (fun o _ => (I o).frame _)
          (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
            (projectedSteps D address (setup c) memo h)).queryStep i E e)
          (x (setup c).pk) served start.matrix +
        M c (guess k) (x (setup c).pk) := by
      simp only [M, cut, hstop k]
      rw [QuantumComp.historyEventMass_acceptStopped_eq_add]
      exact add_le_add le_rfl
        (QuantumComp.historyEventMass_acceptUnstopped_le _ _ _ _ _ _ _ _ _ start.posSemidef)
    have hstopAvg := QuantumComp.average_key_stopMass_le (K := Digest) (fun _ _ h => h)
      (referenceLedger X) Db (fun o _ => (I o).frame _)
      (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
        (projectedSteps D address (setup c) memo h)).queryStep i E e)
      selected locateCall selected_of_locate (x (setup c).pk) served start.posSemidef
      (bound (setup c).pk)
    have hguess := QuantumComp.uniform_historyEventMass_le_add_guess (K := Digest)
      (fun _ _ h => h) (referenceLedger X) Db (fun o _ => (I o).frame _)
      (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
        (projectedSteps D address (setup c) memo h)).queryStep i E e)
      (fun _ => false) guess locate (x (setup c).pk) served start.posSemidef
      (fun k b hk => Or.inr (of_decide_eq_true hk))
    have hfalse : QuantumComp.historyEventMass (fun _ _ h => h) (referenceLedger X) Db
        (fun o _ => (I o).frame _)
        (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
          (projectedSteps D address (setup c) memo h)).queryStep i E e) (fun _ => false)
        (x (setup c).pk) served start.matrix = 0 := by
      simp [QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum]
    rw [hfalse, zero_add] at hguess
    have htr : ENNReal.ofReal start.matrix.trace.re ≤ 1 :=
      ENNReal.ofReal_le_one.2 start.trace_re_le_one
    calc _ ≤ ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ * (QuantumComp.stopMass (fun _ _ h => h)
            (referenceLedger X) (fun i h => decide (locateCall i h = some k)) Db
            (fun o _ => (I o).frame _)
            (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
              (projectedSteps D address (setup c) memo h)).queryStep i E e)
            (x (setup c).pk) served start.matrix + M c (guess k) (x (setup c).pk)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_right (hsplit k) _
      _ = (∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ * QuantumComp.stopMass (fun _ _ h => h)
            (referenceLedger X) (fun i h => decide (locateCall i h = some k)) Db
            (fun o _ => (I o).frame _)
            (fun i E e h => (QuantumRuntime.mk Db (SubState.basis Database.empty)
              (projectedSteps D address (setup c) memo h)).queryStep i E e)
            (x (setup c).pk) served start.matrix) +
          ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ * M c (guess k) (x (setup c).pk) := by
          rw [← Finset.sum_add_distrib]
          simp only [mul_add]
      _ ≤ (s : ℝ≥0∞) * 1 / Fintype.card Digest + (Fintype.card Digest : ℝ≥0∞)⁻¹ * 1 := by
          refine add_le_add (hstopAvg.trans ?_) (hguess.trans ?_)
          · exact ENNReal.div_le_div_right (mul_le_mul_right htr _) _
          · exact mul_le_mul_right htr _
      _ = ENNReal.ofReal (((s : ℝ) + 1) / 2 ^ 128) := by
          have hcard : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 128 := by
            rw [Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
            rfl
          rw [hcard, mul_one, mul_one, ENNReal.ofReal_div_of_pos (by positivity),
            ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.add_div, div_eq_mul_inv (1 : ℝ≥0∞), one_mul]
  calc _ ≤ ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ *
        M c (QuantumComp.acceptStopped (guess k)) (cut (c, k)) := by
        refine (tsum_keyWeight_mul_le eligible _).trans_eq ?_
        exact Finset.sum_congr rfl fun c _ => congrArg _ <|
          Finset.sum_congr rfl fun k _ => congrArg _ (hM c k)
    _ ≤ _ := sum_inv_card_mul_le _ _ hc

/-! ## FreshCoveredDigest -/

/-- The FreshCoveredDigest mass is additive on summable positive semidefinite families. -/
theorem freshCoveredFinish_tsum (setup : Setup) {W : QReg} (U : QReg)
    (y : QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) U) (served : List HashOutput)
    {ι : Type*} (g : ι → Matrix (U × Database D DigestBits) (U × Database D DigestBits) ℂ)
    (hg : Summable g) (hpos : ∀ r, (g r).PosSemidef) :
    freshCoveredFinish D setup U y served (∑' r, g r) =
      ∑' r, freshCoveredFinish D setup U y served (g r) := by
  let p := (compressedRuntime D DigestBits).run₂ .instruments
    (loggedCoverageFinish D setup U y served)
  let Φ := p.branch true
  have hc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hΦ : Φ (∑' r, g r) = ∑' r, Φ (g r) :=
    (hg.hasSum.map Φ hc).tsum_eq.symm
  simp only [freshCoveredFinish]
  change ENNReal.ofReal (Φ (∑' r, g r)).trace.re = ∑' r, ENNReal.ofReal (Φ (g r)).trace.re
  rw [hΦ]
  exact Matrix.ofReal_trace_re_tsum (hg.hasSum.map Φ hc).summable
    fun r => p.posSemidef_branch_apply true (hpos r)

open Classical in
/-- **The averaged FreshCoveredDigest charge.** Over uniformly sampled graph cells and eligible
memo slice keys, the FreshCoveredDigest mass of the ordinary leaves of the stopped runs of the
projected reference is at most the FreshCoveredDigest mass of the unstopped runs, averaged over
the publicly separated cells. -/
theorem sum_fcCharge_le (memo : Bytes → Digest) (seed : Digest) (padding : Padding)
    {L : LocalSig} (I : L.Interp) {W A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X)
      (QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog)) A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState A) (eligible : Cells → Digest → Prop)
    (good : ∀ c k, eligible c k → (⟨k, seed, (c, padding)⟩ : Setup).Good) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    let fc := fun (c : Cells) (b : List HashOutput ×
        (Σ u, QuantumComp₂.Leaf W (Game.Forgery × Game.SigningLog) u)) =>
      freshCoveredFinish D (setup c) b.2.1 b.2.2 b.1
    (∑' ck, keyWeight ck * ∑' b, QuantumComp.unstoppedWeight (QReg.of (Database D DigestBits))
        (fc ck.1) b ((projectedHistoryRun D address (setup ck.1) memo I (cut ck) served).branch
          b start.matrix)) ≤
      ∑' c, (if ¬ HashSeparation.Possible (seed, (setup c).pk.root) then
          (Fintype.card Cells : ℝ≥0∞)⁻¹ else 0) *
        ∑' b, fc c b ((projectedHistoryRun D address (setup c) memo I (x (setup c).pk)
          served).branch b start.matrix) := by
  classical
  intro setup keyWeight start cut fc
  let U := fun c : Cells => ∑' b, fc c b ((projectedHistoryRun D address (setup c) memo I
    (x (setup c).pk) served).branch b start.matrix)
  let sep := fun c : Cells => ¬ HashSeparation.Possible (seed, (setup c).pk.root)
  have hcut (c : Cells) (k : Digest) :
      (∑' b, QuantumComp.unstoppedWeight (QReg.of (Database D DigestBits)) (fc c) b
        ((projectedHistoryRun D address (setup c) memo I (cut (c, k)) served).branch b
          start.matrix)) ≤ U c := by
    have h := QuantumComp.branchWeight_unstoppedWeight_le (fun _ _ h => h) (referenceLedger X)
      (stop k) (QReg.of (Database D DigestBits)) (fun o _ => (I o).frame _)
      (fun i E e h => (QuantumRuntime.mk (QReg.of (Database D DigestBits))
        (SubState.basis Database.empty) (projectedSteps D address (setup c) memo h)).queryStep
          i E e) (fc c) (fun b => freshCoveredFinish_zero D (setup c) b.2.1 b.2.2 b.1)
      (fun b _ _ g hg hpos => freshCoveredFinish_tsum D (setup c) b.2.1 b.2.2 b.1 g hg hpos)
      (fun b _ g hg hpos => freshCoveredFinish_tsum D (setup c) b.2.1 b.2.2 b.1 g hg hpos)
      (x (setup c).pk) served start.posSemidef
    rw [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branchWeight_eq_tsum] at h
    simp only [U, cut, projectedHistoryRun, runWithRuntimeHistory_eq]
    exact h
  calc _ ≤ ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * ∑ k, (Fintype.card Digest : ℝ≥0∞)⁻¹ *
        (if eligible c k then U c else 0) := by
        rw [tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_assoc]
        simp only [keyWeight]
        split_ifs with he
        · exact mul_le_mul_right (hcut c k) _
        · rw [zero_mul]
          exact zero_le
    _ ≤ ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * (if sep c then U c else 0) := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_right ?_ _
        refine sum_inv_card_mul_le _ _ fun k => ?_
        split_ifs with he hs
        · exact le_rfl
        · exact absurd (good c k he).2 hs
        · exact zero_le
        · exact le_rfl
    _ = _ := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [sep, U]
        split_ifs <;> simp

end SLHDSA.SHAKE128s.CanonicalOverlay
