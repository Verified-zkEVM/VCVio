/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.HiddenVerifier

/-!
# Marked addresses in a fixed verifier run

A stock verifier log computed with a fixed table is independent of the sampled marks.
A bound on the mark incidence of each raw input controls the probability of a log hit.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.HiddenVerifier

open Classical in
/-- A fixed verifier log hits sampled marks with weight at most its query budget
times the per-address mark incidence. The marks may be correlated across addresses. -/
theorem sum_ite_wireVerifyLog_marked_le {K : Type} [Fintype K]
    (cache : QueryCache HashSpec) (pk : PublicKey) (forge : Game.Forgery)
    (marked : K → Set Bytes) (weight : K → ℝ≥0∞) (density : ℝ≥0∞)
    (incidence : ∀ input, (∑ k, if input ∈ marked k then weight k else 0) ≤ density) :
    (∑ k, if ∃ input, (∃ entry ∈ wireVerifyLog cache pk forge.message forge.signature,
        entry.1 = .inr input) ∧ input ∈ marked k then weight k else 0) ≤
      (Bridge.verifierCap : ℝ≥0∞) * density := by
  classical
  let log := wireVerifyLog cache pk forge.message forge.signature
  let spec := Game.World FIPS205.Answer
  let charge (k : K) (entry : Σ t : spec.Domain, spec.Range t) : ℝ≥0∞ :=
    match entry.1 with
    | .inl _ => 0
    | .inr input => if input ∈ marked k then weight k else 0
  have covered (k : K) :
      (if ∃ input, (∃ entry ∈ log, entry.1 = .inr input) ∧ input ∈ marked k
        then weight k else 0) ≤ ∑ entry ∈ log.toFinset, charge k entry := by
    split_ifs with hit
    · obtain ⟨input, ⟨entry, he, hinput⟩, hmark⟩ := hit
      have hcharge : charge k entry = weight k := by simp [charge, hinput, hmark]
      rw [← hcharge]
      exact Finset.single_le_sum (fun _ _ => zero_le) (List.mem_toFinset.mpr he)
    · exact zero_le
  refine (Finset.sum_le_sum fun k _ => covered k).trans ?_
  rw [Finset.sum_comm]
  have pointwise (entry : Σ t : spec.Domain, spec.Range t) :
      (∑ k, charge k entry) ≤ density := by
    cases h : entry.1 with
    | inl c => simp [charge, h]
    | inr input => simpa only [charge, h] using incidence input
  refine (Finset.sum_le_sum fun entry _ => pointwise entry).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact log.toFinset_card_le.trans (wire_verify_log_length_le cache pk _ _)

end SLHDSA.SHAKE128s.HiddenVerifier
