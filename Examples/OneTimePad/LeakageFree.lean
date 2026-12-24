/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import Examples.OneTimePad.Basic
public import VCVio.OracleComp.QueryTracking.CountingOracle.Core
public import VCVio.ProgramLogic.Relational.Leakage

/-!
# One-time-pad encryption with a unit trace

`oneTimePad.tracedEncrypt` returns the ciphertext together with the cost accumulated by
`QueryImpl.withCost`. The cost type is `Unit`. Its empty cost and every product of query
charges are all `()`, so even zero queries and several queries give the observer the same trace.

This gives a simple example of a relational trace proof. For any two messages of the same
width, `oneTimePad.otp_traceNoninterference` couples encryptions with equal traces.
`oneTimePad.otp_probLeakFree` then gives equality of what the observer sees.
`oneTimePad.otp_traceNoninterference_post` allows each side to transform its ciphertext
independently because the observer still sees only the trace.

For an observer who sees the ciphertext, `oneTimePad.ciphertextRowsEqual` proves equality of
ciphertext laws for each pair of messages.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace oneTimePad

/-- Draw a uniform `sp`-bit key and return its xor with `msg`. -/
def encryptMsg (sp : ℕ) (msg : BitVec sp) : ProbComp (BitVec sp) := do
  let key ← (oneTimePad sp).keygen
  (oneTimePad sp).encrypt key msg

/-- Run `encryptMsg` with the identity oracle handler and accumulate a `Unit` cost.
The returned pair contains the ciphertext and the single possible trace `()`. -/
def tracedEncrypt (sp : ℕ) (msg : BitVec sp) : ProbComp (BitVec sp × Unit) :=
  (simulateQ ((QueryImpl.id' unifSpec).withCost (fun _ => ())) (encryptMsg sp msg)).run

/-- Traced encryption samples a uniform key, xors it with the message, and pairs the result
with the trace `()`. -/
theorem tracedEncrypt_eq (sp : ℕ) (msg : BitVec sp) :
    tracedEncrypt sp msg = do
      let key ← $ᵗ BitVec sp
      return (key ^^^ msg, ()) := by
  simp [tracedEncrypt, encryptMsg, oneTimePad]

/-- Encryptions of any two messages of width `sp` admit a coupling with equal unit traces. -/
theorem otp_traceNoninterference (sp : ℕ) (msg₀ msg₁ : BitVec sp) :
    Leakage.TraceNoninterference (tracedEncrypt sp msg₀) (tracedEncrypt sp msg₁) := by
  simp only [tracedEncrypt_eq, Leakage.TraceNoninterference]
  rvcgen

/-- At a fixed message width, every message gives the same trace law. -/
theorem otp_probLeakFree (sp : ℕ) (msg₀ msg₁ : BitVec sp) :
    Leakage.ProbLeakFree (tracedEncrypt sp msg₀) (tracedEncrypt sp msg₁) :=
  Leakage.traceNoninterference_implies_probLeakFree (otp_traceNoninterference sp msg₀ msg₁)

/-- The two encryptions still admit a coupling with equal traces after applying possibly
different functions to their ciphertexts. -/
theorem otp_traceNoninterference_post {γ : Type} (sp : ℕ) (msg₀ msg₁ : BitVec sp)
    (f₁ f₂ : BitVec sp → γ) :
    Leakage.TraceNoninterference
      (Prod.map f₁ id <$> tracedEncrypt sp msg₀)
      (Prod.map f₂ id <$> tracedEncrypt sp msg₁) :=
  Leakage.traceNoninterference_map_fst (otp_traceNoninterference sp msg₀ msg₁) f₁ f₂

end oneTimePad
