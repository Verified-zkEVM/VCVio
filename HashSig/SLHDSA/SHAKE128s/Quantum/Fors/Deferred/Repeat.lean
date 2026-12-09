/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
public import VCVio.Quantum.Oracle.Compressed.RecordedAnswer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls

/-!
# Reading a recorded digest during FORS signing

A signing request at a recorded raw address returns the signature assembled
from that digest and preserves the whole incoming joint state on its branch.
-/

public section

open Quantum
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumGame ForsCoverage

/-- The raw byte observer on an already recorded answer has the same branches
as a pure return, including its action on the entire compressed database. -/
theorem run₂_coverageRead_recorded {α : Type} {D : Finset Bytes} {W : QReg}
    (x : D) (word : HashOutput)
    {ρ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ}
    (known : CompressedRecordedAnswer x (bitsEquiv word) ρ) (observe : HashOutput → α) (z : α) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageRead D W x.val observe)).branch z ρ =
      (SubInstrument.pure (observe word)).branch z ρ := by
  classical
  simp only [coverageRead, dite_eq_left x.property, QuantumRuntime.run₂_bind,
    QuantumRuntime.run₂_pure, SubInstrument.bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (bitsEquiv word)]
  · rw [known.read, ite_eq_left rfl, Equiv.symm_apply_apply]
  · intro i hi
    rw [known.read, ite_eq_right hi, map_zero]

/-- An injective observation of an honest raw read records its full 30-byte
digest on the resulting branch. -/
theorem record_coverageRead {α : Type} {D : Finset Bytes} {W : QReg}
    (x : D) (word : HashOutput)
    {ρ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ}
    (total : CompressedTotalTable ρ) (observe : HashOutput → α) (inj : Function.Injective observe) :
    CompressedRecordedAnswer x (bitsEquiv word) (((compressedRuntime D DigestBits).run₂ .instruments
      (coverageRead D W x.val observe)).branch (observe word) ρ) := by
  classical
  simp only [coverageRead, dite_eq_left x.property, QuantumRuntime.run₂_bind,
    QuantumRuntime.run₂_pure, SubInstrument.bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (bitsEquiv word)]
  · rw [Equiv.symm_apply_apply, SubInstrument.branch_pure_self, LinearMap.id_apply]
    exact total.record_read x (bitsEquiv word)
  · intro i hi
    have miss : observe word ≠ observe (bitsEquiv.symm i) := fun h =>
      hi (by rw [inj h, Equiv.apply_symm_apply])
    rw [SubInstrument.branch_pure_of_ne miss, LinearMap.zero_apply]

/-- A successful signing branch records the full raw digest at the address
used by that request, including when the incoming workspace is mixed. -/
theorem record_coverageSign {D : Finset Bytes} {W : QReg} (setup : Setup)
    (memo : Bytes → Digest) (request : Message) {frame : Bytes} (valid : request.frame = some frame)
    (inside : Hashing.messageInput (memo frame) setup.pk frame ∈ D) (word : HashOutput)
    {ρ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ}
    (total : CompressedTotalTable ρ) :
    CompressedRecordedAnswer ⟨_, inside⟩ (bitsEquiv word) (((compressedRuntime D DigestBits).run₂
      .instruments (coverageSign D W setup memo request)).branch
        (some (memo frame, word), assembleSignature setup (some (memo frame, word))) ρ) := by
  simp only [coverageSign, valid]
  apply record_coverageRead ⟨_, inside⟩ word total
  intro a b heq
  exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj heq).1)).2

/-- Signing again at a recorded digest address deterministically reconstructs
the original draw and reply bytes, with zero weight on all other replies. -/
theorem run₂_coverageSign_recorded {D : Finset Bytes} {W : QReg} (setup : Setup)
    (memo : Bytes → Digest) (request : Message) {frame : Bytes} (valid : request.frame = some frame)
    (inside : Hashing.messageInput (memo frame) setup.pk frame ∈ D) (word : HashOutput)
    {ρ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ}
    (known : CompressedRecordedAnswer ⟨_, inside⟩ (bitsEquiv word) ρ) (z : SigningResult) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D W setup memo request)).branch z ρ =
      (SubInstrument.pure (some (memo frame, word),
        assembleSignature setup (some (memo frame, word)))).branch z ρ := by
  simp only [coverageSign, valid]
  exact run₂_coverageRead_recorded ⟨_, inside⟩ word known _ z

end SLHDSA.SHAKE128s.CanonicalOverlay
