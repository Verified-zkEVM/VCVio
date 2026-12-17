/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
public import VCVio.Quantum.Comp.MeanHistoryWork
public import VCVio.Quantum.Oracle.ParallelHybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix

/-!
# Parallel SHAKE queries with the canonical signing ledger

Each direct port applies a simultaneous additive gate to a register of
address and response pairs. Signing uses the same digest draw, reply and
ledger update as the canonical reference. A patch preserving signing
replies is charged on the union of the slots meeting the patch.
-/

public section
open Quantum Matrix
open scoped ENNReal ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Parallel
open QuantumRuntime ForsCoverage
noncomputable section

variable (X : Type) [Fintype X] [DecidableEq X]

/-- One coherent port for each width and one classical port per message. -/
abbrev spec : QuantumOracleSpec where
  Port := ℕ ⊕ Message
  In := Sum.elim (fun k => QReg.of (Fin k → X × DigestBits)) (fun _ => QReg.of Unit)
  Out := Sum.elim (fun k => QReg.of (Fin k → X × DigestBits)) (fun _ => QReg.of Unit)
  Result := Sum.elim (fun _ => Unit) (fun _ => SigningResult)

/-- Signing requests do not advance the rank of direct batches. -/
@[expose] def direct : (spec X).Port → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- Work counts every lane, including repeated addresses. -/
@[expose] def width : (spec X).Port → ℕ := Sum.elim id (fun _ => 0)

/-- Only a classical reply can change the set of opened coordinates. -/
@[expose] def ledger : (i : (spec X).Port) → (spec X).Result i → List HashOutput → List HashOutput
  | .inl _, _, h => h
  | .inr request, r, h => referenceLedger X (.inr request) r h

variable {X} (address : X → Bytes) (setup : Setup) (memo : Bytes → Digest)
local notation "S" => spec X

/-- A fixed reference table shared by every batch and signing request. -/
@[expose] def steps (base : Bytes → HashOutput) (h : List HashOutput) :
    ∀ i, SubInstrument ((S).In i × Unit) ((S).Out i × Unit) ((S).Result i)
  | .inl k => (parallelOracleRuntime
      (fun x => bitsEquiv (reference setup h base (address x)))).step ((), k)
  | .inr request => (referenceRuntime address base memo setup h).step (.inr request)

/-- Each branch has a single Kraus operator. -/
@[expose] def ops (base : Bytes → HashOutput) (h : List HashOutput) :
    ∀ i, (S).Result i → Matrix ((S).Out i × Unit) ((S).In i × Unit) ℂ
  | .inl k, r => parallelOracleKraus (D := QReg.of Unit)
      (fun x => bitsEquiv (reference setup h base (address x))) ((), k) r
  | .inr request, r => tableKraus address (reference setup h base)
      (signingResult memo setup (reference setup h base)) (.inr request) r

/-- Each outcome of a table step acts by conjugation with its Kraus operator. -/
theorem branch (base : Bytes → HashOutput) (h : List HashOutput) (i : (S).Port) (r : (S).Result i) :
    (steps address setup memo base h i).branch r =
      MatrixMap.conj (ops address setup memo base h i r) := by
  cases i with
  | inl k =>
    exact branch_parallelOracleRuntime
      (fun x => bitsEquiv (reference setup h base (address x))) ((), k) r
  | inr request =>
    exact tableRuntime_step_eq_kraus address (reference setup h base)
      (signingResult memo setup (reference setup h base)) (.inr request) r

/-- Terminal instrument retaining the signing ledger and the entire final workspace. -/
@[expose] def terminal (base : Bytes → HashOutput) {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (x : QuantumComp L S Z A) (served : List HashOutput) :
    DSubInstrument (A × Unit) (List HashOutput × (Σ u, Z u)) (fun b => b.2.1 × Unit) :=
  QuantumComp.runWithHistory (QReg.of Unit) (fun _ _ h => h) (ledger X)
    (fun o _ => (I o).frame Unit)
    (fun i E e h => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
      (steps address setup memo base h)).queryStep i E e) x served

variable {K : Type} [Fintype K]

open Classical in
/-- A sampled patch costs four times the per-address incidence per slot.
The terminal event may depend on the patch and on the signing ledger. -/
theorem patched_root_le {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (base : Bytes → HashOutput) (patched : K → Bytes → HashOutput)
    (marked : K → Set Bytes) (weight : K → ℝ≥0∞) (density : ℝ≥0∞)
    (finite : ∀ k, weight k ≠ ⊤) (hd : density ≠ ⊤)
    (agree : ∀ k inp, inp ∉ marked k → base inp = patched k inp)
    (incidence : ∀ inp, (∑ k, if inp ∈ marked k then weight k else 0) ≤ density)
    (sign : ∀ k h request, signingResult memo setup (reference setup h base) request =
      signingResult memo setup (reference setup h (patched k)) request)
    (events : K → Set (List HashOutput × (Σ B, Z B)))
    (x : QuantumComp L S Z A) (served : List HashOutput) (initial : SubState (A × Unit))
    {B : ℝ≥0∞} (bound : WorkBound (direct X) (width X) x B) :
    let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
    let mass b k := (terminal address setup memo b I x served).outcomeMeasure initial (events k)
    (∑' k, weight k * mass (patched k) k) ^ (2⁻¹ : ℝ) ≤
      (∑' k, weight k * mass base k) ^ (2⁻¹ : ℝ) + B * (4 * density) ^ (2⁻¹ : ℝ) := by
  classical
  intro _ mass
  let op := ops address setup memo
  have same k h (i : (S).Port) r (hi : direct X i = false) :
      op base h i r = op (patched k) h i r := by
    cases i with
    | inl => contradiction
    | inr req =>
      dsimp only [op, ops]
      rw [← funext (sign k h)]
      exact tableKraus_signing_eq address _ _ _ req r
  have cost (h : List HashOutput) (i : (S).Port)
      (m : Matrix ((S).In i × Unit) ((S).In i × Unit) ℂ) (hm : m.PosSemidef) :
      (∑' k, weight k * krausWeight (spec := S) (D := QReg.of Unit)
        (fun j r => op base h j r - op (patched k) h j r) i m) ≤
        4 * density * (width X i * ENNReal.ofReal m.trace.re) := by
    cases i with
    | inr req =>
      refine le_trans (b := 0) ?_ bot_le
      apply le_of_eq
      rw [tsum_eq_zero_iff]
      intro k
      suffices krausWeight (spec := S) (D := QReg.of Unit)
          (fun j r => op base h j r - op (patched k) h j r) (.inr req) m = 0 by
        rw [this, mul_zero]
      rw [krausWeight, tsum_eq_zero_iff]
      intro r
      rw [sub_eq_zero.mpr (same k h (.inr req) r rfl), MatrixMap.conj_zero,
        LinearMap.zero_apply, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]
    | inl n =>
      let f := fun b x => bitsEquiv (reference setup h b (address x))
      let M := fun k => address ⁻¹' marked k
      have ha (k : K) (x : X) (hx : x ∉ M k) : f base x = f (patched k) x := by
        unfold f reference
        rw [agree k _ hx]
      have hi (x : X) : ∑ k, Set.indicator (M k) (fun _ => (weight k).toReal) x ≤
          density.toReal := by
        have hi := ENNReal.toReal_mono hd (incidence (address x))
        rw [ENNReal.toReal_sum (fun k _ => by split <;> simp [finite])] at hi
        simpa [M, Set.indicator_apply, apply_ite ENNReal.toReal] using hi
      have est := sum_mul_parallelInputWeight_le (X := X) (Y := DigestBits) (D := QReg.of Unit)
        (fun k => (weight k).toReal) (fun _ => ENNReal.toReal_nonneg) M density.toReal
        ENNReal.toReal_nonneg hi ((), n) hm
      simp only [ENNReal.ofReal_toReal (finite _)] at est
      rw [tsum_fintype]
      change ∑ k, weight k * parallelDisagreementWeight (D := QReg.of Unit)
        (f base) (f (patched k)) ((), n) m ≤ _
      refine le_trans ?_ (show 4 * ((n : ℝ≥0∞) * ENNReal.ofReal density.toReal *
          ENNReal.ofReal m.trace.re) ≤ _ from ?_)
      · refine le_trans ?_ (mul_le_mul le_rfl est bot_le bot_le)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [mul_left_comm (4 : ℝ≥0∞)]
        exact mul_le_mul le_rfl (parallelDisagreementWeight_le (D := QReg.of Unit)
          _ _ _ (ha k) ((), n) hm) bot_le bot_le
      · change _ ≤ 4 * density * (n * ENNReal.ofReal m.trace.re)
        rw [ENNReal.ofReal_toReal hd]
        exact le_of_eq (by ac_rfl)
  have cmp := mean_event_root_le (D := QReg.of Unit) (spec := S) I (direct X) (width X)
    (fun _ _ h => h) (ledger X)
    (SubState.basis ()) (steps address setup memo base) weight
    (branch address setup memo base) (fun k => branch address setup memo (patched k))
    same (4 * density) cost (fun k b => decide (b ∈ events k)) bound served initial
  have eq (b : Bytes → HashOutput) (k : K) :
      QuantumComp.historyEventMass (fun _ _ h => h) (ledger X) (QReg.of Unit)
        (fun o _ => (I o).frame Unit)
        (fun i E e h => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
          (steps address setup memo b h)).queryStep i E e)
        (fun leaf => decide (leaf ∈ events k)) x served initial.matrix = mass b k :=
    QuantumComp.historyEventMass_eq_outcomeMeasure (fun _ _ h => h) (ledger X)
      (QReg.of Unit) (fun o _ => (I o).frame Unit)
      (fun i E e h => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
        (steps address setup memo b h)).queryStep i E e) (events k) .of_discrete x served initial
  dsimp only at cmp
  convert cmp using 2
  · exact tsum_congr fun k => congrArg (weight k * ·) (eq (patched k) k).symm
  · apply congrArg (fun t : ℝ≥0∞ => t ^ (2⁻¹ : ℝ))
    exact tsum_congr fun k => congrArg (weight k * ·) (eq base k).symm

end
end SLHDSA.SHAKE128s.CanonicalOverlay.Parallel
