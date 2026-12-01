/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CoverageBudget
public import VCVio.Quantum.Oracle.Compressed.TotalTable
import VCVio.Quantum.Oracle.Compressed.Size

/-!
# Database support in the compiled FORS experiment

Each direct query, signing read and terminal coverage read receives a compressed
state that represents total functions. Decompressing a cell exposes a present
answer while every other cell stays compressed. The database population before any of
those calls is bounded by the two source budgets combined.
-/

public section

open Quantum

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ShareGame QuantumGame ForsCoverage

variable {B : ℕ} {E : QReg} (D : Finset Bytes)
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (memo : Bytes → Digest)
  (a : Adversary B E (PublicKeyCore FIPS205.core))

/-- Decompressing any one cell at a physical call exposes a present answer there.
This includes repeated signing reads and the terminal digest read. -/
theorem wireCoverageProgram_forallQueries_decompressAt :
    let R := compressedRuntime D DigestBits
    R.ForallQueries .instruments
      (fun _ W state => ∀ x : D,
        QuerySupportedOn (fun p => p.1.2 x) {u | u ≠ none}
          (((MatrixMap.conj (compressAt DigestBits x)).amplifyLeft
            (D × DigestBits)).amplify W state))
      (wireCoverageProgram D inside setup memo a) (a.initial.prod R.init).matrix := by
  exact forallQueries_decompressAt_compressedRuntime (X := D) (Y := DigestBits)
    .instruments (wireCoverageProgram D inside setup memo a) a.initial

/-- Before a physical call, every occupied-cell count is bounded by the source caps
(q+s). The terminal observer can spend one further call after this bound applies. -/
theorem wireCoverageProgram_forallQueries_databaseSize {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    let R := compressedRuntime D DigestBits
    R.ForallQueries .instruments
      (fun _ _ state => QuerySupportedOn (fun p => p.1.2.size) (Set.Iic (q + s)) state)
      (wireCoverageProgram D inside setup memo a) (a.initial.prod R.init).matrix := by
  exact forallQueries_compressedRuntime .instruments (q := q + s + 1) (t := 0) (n := q + s)
    (fun port => by cases port; exact wireCoverageProgram_queryBound D inside setup memo a cap)
    (by simp) (databaseSupportedOn_kronecker_single_empty a.initial.matrix)

end SLHDSA.SHAKE128s.CanonicalOverlay
