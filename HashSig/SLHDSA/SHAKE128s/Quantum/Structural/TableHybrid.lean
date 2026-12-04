/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
public import VCVio.Quantum.Comp.HistoryEventHybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal

/-!
# Sampled table patches in the canonical reference run

The canonical open overlay preserves agreement away from the addresses of a base-table
patch. When the signer gives the same replies, a patch with bounded incidence at
each address costs only the adversary's direct queries. The terminal event may
depend on the sampled patch and on the actual signing ledger.
-/

public section

open Quantum Matrix
open scoped ENNReal Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K]
  {L : LocalSig} {Z : QReg → Type} {A : QReg}

open Classical in
/-- A base-table patch preserving signing replies changes the mean root outcome mass
by at most the direct-query budget times twice the square root of its address incidence. -/
theorem rpow_inv_two_meanPatchedOutcome_le (I : L.Interp)
    (address : X → Bytes) (setup : Setup) (memo : Bytes → Digest)
    (base : Bytes → HashOutput) (patched : K → Bytes → HashOutput)
    (marked : K → Set Bytes) (weight : K → ℝ≥0∞) (density : ℝ≥0∞)
    (agree : ∀ k inp, inp ∉ marked k → base inp = patched k inp)
    (incidence : ∀ inp, (∑ k, if inp ∈ marked k then weight k else 0) ≤ density)
    (sign : ∀ k h request, signingResult memo setup (reference setup h base) request =
      signingResult memo setup (reference setup h (patched k)) request)
    (events : K → Set (List HashOutput × (Σ B, Z B)))
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (initial : SubState (A × Unit)) (q : ℕ) (cap : x.IsQueryBoundAt (.inl ()) q) :
    let : MeasurableSpace (List HashOutput × (Σ B, Z B)) := ⊤
    let mass b k := (referenceTerminal address b memo I setup x served).outcomeMeasure
      initial (events k)
    (∑' k, weight k * mass (patched k) k) ^ (2⁻¹ : ℝ) ≤
      (∑' k, weight k * mass base k) ^ (2⁻¹ : ℝ) +
        (q : ℝ≥0∞) * (4 * density) ^ (2⁻¹ : ℝ) := by
  classical
  intro _ mass
  let rt b h := referenceRuntime address b memo setup h
  let ops b h := tableKraus address (reference setup h b)
    (signingResult memo setup (reference setup h b))
  have kraus b h i r : ((rt b h).step i).branch r = MatrixMap.conj (ops b h i r) :=
    tableRuntime_step_eq_kraus address _ _ i r
  have same k h (i : (referenceSpec X).Port) r (hi : referenceDirect X i = false) :
      ops base h i r = ops (patched k) h i r := by
    cases i with
    | inl u => simp [referenceDirect] at hi
    | inr request =>
      dsimp [ops]
      rw [← funext (sign k h)]
      exact tableKraus_signing_eq address _ _ _ request r
  have selects (i : (referenceSpec X).Port) : referenceDirect X i = true ↔ i = .inl () := by
    cases i <;> simp [referenceDirect]
  have rank (n : ℕ) :
      (∑' k, weight k * QuantumRuntime.rankKrausWeight I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis ())
        (s₀ := fun h => (rt base h).step)
        (fun h i r => ops base h i r - ops (patched k) h i r) x served initial.matrix n) ≤
        4 * density := by
    let arrivals := referencePrefix address base memo I setup x served n
    simp only [QuantumRuntime.rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum,
      ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    calc
      _ ≤ ∑' a, (4 * density) * ENNReal.ofReal (arrivals.branch a initial.matrix).trace.re := by
        refine tsum_le_tsum fun a => ?_
        rcases a with ⟨h, B, i, E, e⟩
        cases i with
        | inl u =>
          cases u
          change B.carrier ≃ (X × ForsCoverage.DigestBits) × E.carrier at e
          let a : QueryArrival (referenceSpec X) (List HashOutput) := ⟨h, B, .inl (), E, e⟩
          let incoming := QuantumRuntime.callInput e Unit (arrivals.branch a initial.matrix)
          have positive := QuantumRuntime.posSemidef_callInput e
            (arrivals.posSemidef_branch_apply a initial.posSemidef)
          have tableAgree (k : K) (i : X) (hi : address i ∉ marked k) :
              reference setup h base (address i) = reference setup h (patched k) (address i) := by
            unfold reference
            rw [agree k _ hi]
          have estimate := Quantum.sum_mul_oracle_disagreement_le
            (fun _ i => ForsCoverage.bitsEquiv (reference setup h base (address i)))
            (fun k i => ForsCoverage.bitsEquiv (reference setup h (patched k) (address i)))
            (fun k => address ⁻¹' marked k) weight density
            (fun k i hi => congrArg ForsCoverage.bitsEquiv (tableAgree k i hi))
            (fun i => incidence (address i)) positive
          simp only [QuantumRuntime.arrivalKrausWeight_eq]
          change (∑' k, weight k * ∑' r : Unit, ENNReal.ofReal (MatrixMap.conj
            (ops base h (.inl ()) r - ops (patched k) h (.inl ()) r)
            incoming).trace.re) ≤ _
          dsimp only [incoming] at estimate
          rw [QuantumRuntime.trace_callInput] at estimate
          simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
          refine (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)).trans estimate
          apply congrArg (weight k * ·)
          apply congrArg (fun U => ENNReal.ofReal (MatrixMap.conj U incoming).trace.re)
          dsimp only [ops]
          rw [tableKraus_direct, tableKraus_direct]
          have distribute {T : Type} (U V : Matrix T T ℂ) :
              U ⊗ₖ (1 : Matrix Unit Unit ℂ) - V ⊗ₖ (1 : Matrix Unit Unit ℂ) =
                (U - V) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
            ext a b
            simp [kroneckerMap_apply]
          exact distribute _ _
        | inr request =>
          let a : QueryArrival (referenceSpec X) (List HashOutput) := ⟨h, B, .inr request, E, e⟩
          change (∑' k, weight k * QuantumRuntime.arrivalKrausWeight
            (fun h i r => ops base h i r - ops (patched k) h i r)
            a (arrivals.branch a initial.matrix)) ≤ _
          have zero (k : K) :
              QuantumRuntime.arrivalKrausWeight (D := QReg.of Unit)
                (fun h i r => ops base h i r - ops (patched k) h i r)
                a (arrivals.branch a initial.matrix) = 0 := by
            rw [QuantumRuntime.arrivalKrausWeight_eq]
            change (∑' r : SigningResult, ENNReal.ofReal (MatrixMap.conj
              (ops base h (.inr request) r - ops (patched k) h (.inr request) r)
              (QuantumRuntime.callInput e Unit (arrivals.branch a initial.matrix))).trace.re) = 0
            have unchanged (r : SigningResult) :
                ops base h (.inr request) r = ops (patched k) h (.inr request) r :=
              same k h (.inr request) r rfl
            simp only [unchanged, sub_self, MatrixMap.conj_zero, LinearMap.zero_apply,
              Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, tsum_zero]
          simp only [zero, mul_zero, tsum_zero]
          exact zero_le
      _ ≤ _ := by
        have trace_le : ENNReal.ofReal initial.matrix.trace.re ≤ 1 := by
          simpa using ENNReal.ofReal_le_ofReal initial.trace_re_le_one
        rw [ENNReal.tsum_mul_left]
        calc
          _ ≤ (4 * density) * 1 := mul_le_mul le_rfl
            ((arrivals.isCPTNIFamily.tsum_ofReal_trace_re_le initial.posSemidef).trans trace_le)
            bot_le bot_le
          _ = _ := mul_one _
  have compare := QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le I (referenceDirect X)
    (fun _ _ h => h) (referenceLedger X) (SubState.basis ()) weight
    (fun _ => kraus base) (fun k => kraus (patched k)) same
    (fun k b => decide (b ∈ events k)) (fun _ => x) served
    initial.posSemidef (.inl ()) selects q (fun _ => cap) _ rank
  have event_eq (b : Bytes → HashOutput) (k : K) :
      QuantumComp.historyEventMass (fun _ _ h => h) (referenceLedger X)
        (QReg.of Unit) (fun o _ => (I o).frame Unit)
        (fun i E e h => (rt b h).queryStep i E e)
        (fun leaf => decide (leaf ∈ events k)) x served initial.matrix = mass b k := by
    unfold mass referenceTerminal
    exact QuantumComp.historyEventMass_eq_outcomeMeasure (fun _ _ h => h) (referenceLedger X)
      (QReg.of Unit) (fun o _ => (I o).frame Unit)
      (fun i E e h => (rt b h).queryStep i E e) (events k) .of_discrete x served initial
  dsimp only at compare
  convert compare using 2
  · exact tsum_congr fun k => congrArg (weight k * ·) (event_eq (patched k) k).symm
  · apply congrArg (fun t : ℝ≥0∞ => t ^ (2⁻¹ : ℝ))
    exact tsum_congr fun k => congrArg (weight k * ·) (event_eq base k).symm

end SLHDSA.SHAKE128s.CanonicalOverlay
