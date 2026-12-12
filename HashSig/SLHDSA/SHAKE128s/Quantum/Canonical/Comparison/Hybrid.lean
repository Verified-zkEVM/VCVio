/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
public import VCVio.Quantum.Comp.HistoryHybrid
public import VCVio.Quantum.Oracle.OracleDisagreement
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal

/-!
# Hidden-value hybrid for the canonical SHAKE table

The full and open overlays share each classical signing transition on good setups.
A direct discrepancy charges the same unopened-match weight counted by the reference
prefix. A common terminal contraction can observe the signing ledger and the final output.
-/

public section

open ProbabilityTheory.UniformTable

open Quantum Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph

variable {X : Type} [Fintype X] [DecidableEq X]
  (address : X → Bytes) (base : Bytes → HashOutput) (memo : Bytes → Digest)
  (setup : Setup)

/-- The digest draw and wire reply for one signing request at a fixed table and memo. -/
@[expose]
noncomputable def signingResult (f : Bytes → HashOutput) (request : Message) :
    SigningResult :=
  let d := drawSigningDigest f setup.pk memo request
  (d, assembleSignature setup d)

private noncomputable abbrev fullRuntime : QuantumRuntime (referenceSpec X) :=
  tableRuntime address (full setup base) (signingResult memo setup (full setup base))

open Classical in
private noncomputable def signingKraus (d r : SigningResult) :
    Matrix (Unit × Unit) (Unit × Unit) ℂ :=
  if r = d then 1 else 0

/-- A single Kraus operator for each result of the direct-query and signing runtime. -/
noncomputable def tableKraus (f : Bytes → HashOutput) (sign : Message → SigningResult) :
    (i : (referenceSpec X).Port) → (referenceSpec X).Result i →
      Matrix ((referenceSpec X).Out i × Unit) ((referenceSpec X).In i × Unit) ℂ
  | .inl _, _ =>
    oracleUnitary (fun x => ForsCoverage.bitsEquiv (f (address x))) ⊗ₖ
      (1 : Matrix Unit Unit ℂ)
  | .inr request, r => signingKraus (sign request) r

/-- A direct port uses the additive oracle gate and preserves runtime memory. -/
theorem tableKraus_direct (f : Bytes → HashOutput) (sign : Message → SigningResult) :
    tableKraus address f sign (.inl ()) () =
      oracleUnitary (fun x => ForsCoverage.bitsEquiv (f (address x))) ⊗ₖ
        (1 : Matrix Unit Unit ℂ) := by
  unfold tableKraus
  rfl

/-- A signing Kraus operator depends only on the classical signing result. -/
theorem tableKraus_signing_eq (f g : Bytes → HashOutput) (sign : Message → SigningResult)
    (request : Message) (r : SigningResult) :
    tableKraus address f sign (.inr request) r = tableKraus address g sign (.inr request) r := by
  unfold tableKraus
  rfl

/-- Each branch of the raw table runtime is conjugation by its table Kraus operator. -/
theorem tableRuntime_step_eq_kraus (f : Bytes → HashOutput) (sign : Message → SigningResult)
    (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i) :
    ((tableRuntime address f sign).step i).branch r =
      MatrixMap.conj (tableKraus address f sign i r) := by
  cases i with
  | inl u =>
    cases u
    cases r
    rw [tableKraus_direct]
    change ((oracleQuery (fun x => ForsCoverage.bitsEquiv (f (address x)))).frame Unit).branch
      () = _
    rw [DSubInstrument.branch_frame_apply, branch_oracleQuery_apply, MatrixMap.amplify_conj]
    rfl
  | inr request =>
    classical
    change SigningResult at r
    let d := sign request
    change
      (SubInstrument.pure d : SubInstrument (Unit × Unit) (Unit × Unit) SigningResult).branch r =
        MatrixMap.conj (signingKraus d r)
    unfold signingKraus
    obtain rfl | h := eq_or_ne r d
    · rw [ite_eq_left rfl, SubInstrument.branch_pure_self, MatrixMap.conj_one]
    · rw [ite_eq_right h, SubInstrument.branch_pure_of_ne h, MatrixMap.conj_zero]

private noncomputable abbrev overlayKraus (f : Bytes → HashOutput) :=
  tableKraus address f (signingResult memo setup f)

private theorem reference_step_eq_kraus (h : List HashOutput) (i : (referenceSpec X).Port)
    (r : (referenceSpec X).Result i) :
    ((referenceRuntime address base memo setup h).step i).branch r =
      MatrixMap.conj (overlayKraus address memo setup (reference setup h base) i r) :=
  tableRuntime_step_eq_kraus address _ _ i r

private theorem full_step_eq_kraus (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i) :
    ((fullRuntime address base memo setup).step i).branch r =
      MatrixMap.conj (overlayKraus address memo setup (full setup base) i r) :=
  tableRuntime_step_eq_kraus address _ _ i r

private theorem overlayKraus_eq_of_sign (good : setup.Good) (h : List HashOutput)
    (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i)
    (hi : referenceDirect X i = false) :
    overlayKraus address memo setup (reference setup h base) i r =
      overlayKraus address memo setup (full setup base) i r := by
  cases i with
  | inl u => simp [referenceDirect] at hi
  | inr request =>
    change SigningResult at r
    change signingKraus (signingResult memo setup (reference setup h base) request) r =
      signingKraus (signingResult memo setup (full setup base) request) r
    apply congrArg (fun d => signingKraus d r)
    unfold signingResult
    rw [drawSigningDigest_reference_eq_full setup good]

private abbrev Arrival (X : Type) [Fintype X] [DecidableEq X] :=
  QueryArrival (referenceSpec X) (List HashOutput)

private theorem arrival_disagreement_le (good : setup.Good) (a : Arrival X)
    (ρ : SubState (a.input × Unit)) :
    QuantumRuntime.arrivalKrausWeight (D := QReg.of Unit)
      (fun h i r => overlayKraus address memo setup (reference setup h base) i r -
        overlayKraus address memo setup (full setup base) i r) a ρ.matrix ≤
      4 * ENNReal.ofReal (arrivalMatchWeight address setup a ρ) := by
  classical
  rcases a with ⟨h, B, i, E, e⟩
  cases i with
  | inl u =>
    cases u
    let f := fun p => ForsCoverage.bitsEquiv (reference setup h base (address p))
    let g := fun p => ForsCoverage.bitsEquiv (full setup base (address p))
    let S : Set X := {p | UnopenedMatch (opened setup h) setup.table.1
      (locateGuess setup.publicSeed (address p))}
    have agree : ∀ p ∉ S, f p = g p := by
      intro p hp
      apply congrArg ForsCoverage.bitsEquiv
      by_contra hne
      exact hp (unopenedMatch_of_reference_ne_full setup h base (address p) hne)
    simp only [QuantumRuntime.arrivalKrausWeight_eq]
    change (∑' _ : Unit, ENNReal.ofReal (MatrixMap.conj
      ((oracleUnitary f ⊗ₖ (1 : Matrix Unit Unit ℂ)) - (oracleUnitary g ⊗ₖ
        (1 : Matrix Unit Unit ℂ))) (QuantumRuntime.callInput e Unit ρ.matrix)).trace.re) ≤ _
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    have difference : (oracleUnitary f ⊗ₖ (1 : Matrix Unit Unit ℂ)) -
        (oracleUnitary g ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
        (oracleUnitary f - oracleUnitary g) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
      ext a b
      simp [kroneckerMap_apply]
    rw [difference, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    refine (re_trace_oracle_disagreement_le f g S agree
      (QuantumRuntime.posSemidef_callInput e ρ.posSemidef)).trans_eq ?_
    have hsum := QuantumRuntime.sum_diag_callInput_indicator e
      {b : (X × ForsCoverage.DigestBits) × Unit | b.1.1 ∈ S} ρ.matrix
    exact congrArg ((4 : ℝ) * ·)
      (hsum.trans (arrivalMatchWeight_direct address setup h B E e ρ).symm)
  | inr request =>
    let A₀ := signingResult memo setup (reference setup h base) request
    let A₁ := signingResult memo setup (full setup base) request
    have eq : A₀ = A₁ := by
      dsimp [A₀, A₁, signingResult]
      rw [drawSigningDigest_reference_eq_full setup good]
    simp only [QuantumRuntime.arrivalKrausWeight_eq]
    change (∑' r : SigningResult,
      ENNReal.ofReal (MatrixMap.conj (signingKraus A₀ r - signingKraus A₁ r)
        (QuantumRuntime.callInput e Unit ρ.matrix)).trace.re) ≤ _
    rw [eq]
    simp

variable {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
  (x : QuantumComp L (referenceSpec X) Z A)
  (served : List HashOutput)

/-- Terminal instrument with coherent calls answered by the complete canonical table. -/
noncomputable def fullTerminal :
    DSubInstrument (A × Unit) (List HashOutput × (Σ u, Z u)) (fun b => b.2.1 × Unit) :=
  QuantumRuntime.runWithRuntimeHistory I (fun _ _ h => h) (referenceLedger X) (SubState.basis ())
    (fun _ => (fullRuntime address base memo setup).step) x served

/-- Erasing the analysis ledger leaves the ordinary run against the full canonical table. -/
theorem bind_fullTerminal_ret_eq_run :
    (fullTerminal address base memo setup I x served).bind
      (fun b => DSubInstrument.ret (fun z : Σ u, Z u => z.1 × Unit) b.2) =
    (tableRuntime address (full setup base)
      (signingResult memo setup (full setup base))).run I x := by
  rw [fullTerminal, QuantumRuntime.runWithRuntimeHistory_eq]
  exact QuantumComp.bind_runWithHistory_ret_eq_run
    (fun _ _ h => h) (referenceLedger X) _ I x served

private theorem rank_disagreement_le (good : setup.Good) (initial : SubState (A × Unit))
    (rank : ℕ) :
    QuantumRuntime.rankKrausWeight I (referenceDirect X) (fun _ _ h => h) (referenceLedger X)
      (SubState.basis ()) (s₀ := fun h => (referenceRuntime address base memo setup h).step)
      (fun h i r => overlayKraus address memo setup (reference setup h base) i r -
        overlayKraus address memo setup (full setup base) i r) x served initial.matrix rank ≤
      4 * ENNReal.ofReal
        (directMatchMass address base memo I (fun _ => x) served initial setup rank) := by
  classical
  let p := referencePrefix address base memo I setup x served rank
  let w := fun a => arrivalMatchWeight address setup a (p.post initial a)
  have hnonneg (a : Arrival X) : 0 ≤ w a := arrivalMatchWeight_nonneg address setup a _
  have hsum : Summable w :=
    Summable.of_nonneg_of_le hnonneg (fun a => arrivalMatchWeight_le_trace address setup a _)
      (p.isCPTNIFamily.summable_trace_re_apply initial.posSemidef)
  have hmass : directMatchMass address base memo I (fun _ => x) served initial setup rank =
      ∑' a, w a := by
    exact directMatchMass_eq_tsum_arrivalMatchWeight address base memo I _ served initial setup rank
  rw [hmass, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, ← ENNReal.tsum_mul_left]
  rw [QuantumRuntime.rankKrausWeight_eq]
  change p.branchWeight _ initial.matrix ≤ _
  rw [DSubInstrument.branchWeight_eq_tsum]
  exact tsum_le_tsum fun a => arrival_disagreement_le address base memo setup good a
    (p.post initial a)

/-- On a good setup the full-overlay root weight is at most the open-overlay root weight
plus twice the sum of the roots of the reference unopened-match masses. Signing leaves the
direct rank unchanged. The terminal contraction can observe the ledger and output. -/
theorem rpow_inv_two_fullTerminal_le (good : setup.Good)
    {Y : (List HashOutput × (Σ u, Z u)) → Type} [∀ b, Fintype (Y b)]
    (O : ∀ b, Matrix (Y b) (b.2.1 × Unit) ℂ)
    (contract : ∀ b, (1 - (O b)ᴴ * O b).PosSemidef)
    (initial : SubState (A × Unit)) :
    (∑' b, ENNReal.ofReal (MatrixMap.conj (O b)
      ((fullTerminal address base memo setup I x served).branch b
        initial.matrix)).trace.re) ^ (2⁻¹ : ℝ) ≤
    (∑' b, ENNReal.ofReal (MatrixMap.conj (O b)
      ((referenceTerminal address base memo I setup x served).branch b
        initial.matrix)).trace.re) ^ (2⁻¹ : ℝ) +
    ∑' rank, (4 * ENNReal.ofReal
      (directMatchMass address base memo I (fun _ => x) served initial setup rank)
      ) ^ (2⁻¹ : ℝ) := by
  have h := QuantumRuntime.rpow_inv_two_trace_historyRun_le I (referenceDirect X)
    (fun _ _ h => h) (referenceLedger X) (SubState.basis ())
    (reference_step_eq_kraus address base memo setup)
    (fun _ => full_step_eq_kraus address base memo setup)
    (overlayKraus_eq_of_sign address base memo setup good) x served O contract initial.posSemidef
  simp only [fullTerminal, referenceTerminal, QuantumRuntime.runWithRuntimeHistory_eq] at h ⊢
  refine h.trans (add_le_add le_rfl ?_)
  refine tsum_le_tsum fun n => ENNReal.rpow_le_rpow
    (rank_disagreement_le address base memo setup I x served good initial n) (by norm_num)

open Classical in
/-- The full-overlay root probability of a terminal event is bounded by its open-overlay
root probability and the charges on the open run's direct arrivals. -/
theorem rpow_inv_two_fullTerminal_event_le (good : setup.Good)
    (initial : SubState (A × Unit)) (accept : List HashOutput × (Σ u, Z u) → Prop) :
    (∑' b, if accept b then ENNReal.ofReal
      (((fullTerminal address base memo setup I x served).branch b initial.matrix).trace.re)
      else 0) ^ (2⁻¹ : ℝ) ≤
    (∑' b, if accept b then ENNReal.ofReal
      (((referenceTerminal address base memo I setup x served).branch b
        initial.matrix).trace.re)
      else 0) ^ (2⁻¹ : ℝ) +
    ∑' rank, (4 * ENNReal.ofReal
      (directMatchMass address base memo I (fun _ => x) served initial setup rank)
      ) ^ (2⁻¹ : ℝ) := by
  let O (b : List HashOutput × (Σ u, Z u)) : Matrix (b.2.1 × Unit) (b.2.1 × Unit) ℂ :=
    if accept b then 1 else 0
  have hO b : (1 - (O b)ᴴ * O b).PosSemidef := by
    by_cases hb : accept b <;> simp [O, hb, Matrix.PosSemidef.zero, Matrix.PosSemidef.one]
  have evaluate (b : List HashOutput × (Σ u, Z u))
      (M : Matrix (b.2.1 × Unit) (b.2.1 × Unit) ℂ) :
      ENNReal.ofReal (MatrixMap.conj (O b) M).trace.re =
        if accept b then ENNReal.ofReal M.trace.re else 0 := by
    by_cases hb : accept b <;> simp [O, hb, MatrixMap.conj_one, MatrixMap.conj_zero]
  simpa only [evaluate] using
    (rpow_inv_two_fullTerminal_le address base memo setup I x served good O hO initial)

end SLHDSA.SHAKE128s.CanonicalOverlay
