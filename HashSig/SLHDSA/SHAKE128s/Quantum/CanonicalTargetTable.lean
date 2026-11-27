/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalSampling
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalTarget
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay

/-!
# Raw answers at structural target addresses

An input with a canonical target carries a deviating payload. It belongs to the
finite canonical domain, but its answer comes from the base table at every ledger.
-/

public section

open OracleComp OracleSpec
open SLHDSA.SHAKE128s.CanonicalGraph

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ShareGame CanonicalTarget

/-- The canonical domain includes every structurally targeted payload. -/
theorem mem_canonicalDomain_of_canonicalTarget_some {seed : Digest} {cells : Cells}
    {input : Bytes} {target : Digest} (h : canonicalTarget seed cells input = some target) :
    input ∈ canonicalDomain := by
  obtain ⟨parent, candidates, rfl, _, _⟩ := canonicalTarget_some_iff.mp h
  exact canonicalInput_mem_canonicalDomain seed candidates parent

/-- A deviating structural address has no programmed canonical entry. -/
theorem warm_eq_none_of_canonicalTarget_some (setup : Setup)
    {input : Bytes} {target : Digest}
    (h : canonicalTarget setup.publicSeed setup.table.1 input = some target) :
    setup.warm input = none := by
  by_contra hn
  obtain ⟨parent, rfl⟩ := Programming.cacheFrom_empty_canonical setup.publicSeed setup.table.1
    (fullOutput setup.table.1 setup.table.2) Programming.order input hn
  rw [canonicalTarget_canonical] at h
  contradiction

/-- A structurally targeted address uses the base answer in the full graph overlay. -/
theorem full_eq_base_of_canonicalTarget_some (setup : Setup) (base : Bytes → HashOutput)
    {input : Bytes} {target : Digest}
    (h : canonicalTarget setup.publicSeed setup.table.1 input = some target) :
    full setup base input = base input := by
  rw [full, warm_eq_none_of_canonicalTarget_some setup h]
  rfl

/-- A structurally targeted address uses the base answer at every open ledger. -/
theorem reference_eq_base_of_canonicalTarget_some (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) {input : Bytes} {target : Digest}
    (h : canonicalTarget setup.publicSeed setup.table.1 input = some target) :
    reference setup served base input = base input := by
  unfold reference
  cases ho : openAt setup served input with
  | none => rfl
  | some output =>
    have hw := ShareUntilBad.openAt_le_warm setup served input output ho
    rw [warm_eq_none_of_canonicalTarget_some setup h] at hw
    contradiction

end SLHDSA.SHAKE128s.CanonicalOverlay
