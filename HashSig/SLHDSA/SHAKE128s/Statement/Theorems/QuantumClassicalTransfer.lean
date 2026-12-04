/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.ClassicalWindow
public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability

/-!
# The quantum benchmark for classical SHAKE-128s adversaries

A classical adversary within the two syntactic caps has a finite-window representative in
the quantum signature game. Its strong-forgery probability is preserved.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s

/-- The single-key, deterministic pure-mode SHAKE-128s strong-forgery probability is below
`2⁻²⁷` for a classical adversary with at most `2⁴⁸` direct hash calls and `2⁶⁴` signing attempts
on every syntactic path. The game uses one shared ideal 30-byte SHAKE256 oracle.
The finite direct-query window is obtained from the adversary and the honest signing
reply format. -/
theorem slhDsa_qrom_sufCma_classical_27
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (hashCap : ∀ pk, IsQueryBoundP (a.main pk) (SignatureAlg.IsHashQuery
      (hs := Bytes →ₒ FIPS205.Answer) (M := Message) (S := Option Bytes)) q)
    (signCap : ∀ pk, IsQueryBoundP (a.main pk) (SignatureAlg.IsSignQuery
      (hs := Bytes →ₒ FIPS205.Answer) (M := Message) (S := Option Bytes)) s)
    (hq : q ≤ 2 ^ 48) (hs : s ≤ 2 ^ 64) :
    (Game.securityGame FIPS205.scheme).advantage () a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  obtain ⟨_, b, cap, equal⟩ := QuantumGame.exists_boundedClassicalEmbedding a hashCap signCap
  rw [← equal]
  exact slhDsa_qrom_sufCma_27 (E := Quantum.QReg.of Unit) b cap hq hs

end SLHDSA.SHAKE128s
