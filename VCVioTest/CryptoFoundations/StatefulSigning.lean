/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.Stateful

/-!
# Signing transcripts with a private state

A repeated message can receive different signatures. The public budget charges both
requests and the hashes that the signer can perform on each request.
-/

public section

open OracleComp OracleSpec SignatureAlg

namespace VCVioTest.StatefulSigning

/-- Private draws have large indices and small replies. -/
abbrev draws : OracleSpec.{1, 0} Type := fun X => X

/-- Draws share the ambient interface with a Boolean hash oracle. -/
abbrev ambient := draws + (Bool →ₒ Bool)

/-- A signing request carries a Boolean message and returns a sequence number. -/
abbrev client := ambient + (Bool →ₒ ℕ)

/-- Count public hash and signing calls separately. -/
def charge : client.Domain → ℕ × ℕ
  | .inl (.inl _) => (0, 0)
  | .inl (.inr _) => (1, 0)
  | .inr _ => (0, 1)

/-! ### The win tests on a stateful run

A counter signs, its verifier accepts everything, and the client asks for one signature on `true`.
The cases fail if the log misses the reply, if it records another message or signature, or if the
transcript confuses the forgery with the logged reply. -/

/-- The client asks for a signature on `true` and returns the forgery `forge` of the reply. -/
def counterRun (forge : ℕ → Bool × ℕ) : OracleComp ambient (UnforgeableTranscript Bool Unit ℕ ℕ) :=
  statefulTranscriptExperiment (pure ((), 0)) (fun _ n _ => pure (n, n + 1))
    (fun _ _ _ => pure true) fun _ => forge <$> client.query (.inr true)

theorem counterRun_eq (forge : ℕ → Bool × ℕ) :
    counterRun forge = pure ⟨(), 0, [⟨true, 0⟩], (forge 0).1, (forge 0).2, true⟩ := by
  simp [counterRun, statefulTranscriptExperiment, runWithStatefulSigner,
    runWithLoggedOracle_map, runWithLoggedOracle_query_inr]

-- A new message wins the ordinary game.
example : (·.wins) <$> counterRun (fun sig => (false, sig)) = pure true := by
  simp [counterRun_eq, UnforgeableTranscript.wins_eq_true_iff]

-- A new signature on the signed message wins only the strong game.
example : (·.wins) <$> counterRun (fun sig => (true, sig + 1)) = pure false := by
  simp [counterRun_eq, Bool.eq_false_iff, UnforgeableTranscript.wins_eq_true_iff]

example : (·.strongWins) <$> counterRun (fun sig => (true, sig + 1)) = pure true := by
  simp [counterRun_eq, UnforgeableTranscript.strongWins_eq_true_iff]

-- Replaying the reply wins neither game.
example : (·.strongWins) <$> counterRun (fun sig => (true, sig)) = pure false := by
  simp [counterRun_eq, Bool.eq_false_iff, UnforgeableTranscript.strongWins_eq_true_iff]

/-- A reply can depend on the private state even if the message repeats. The run ends in the state
from which a later phase continues. -/
def twice : OracleComp client (ℕ × ℕ) := do
  let first ← client.query (.inr true)
  let second ← client.query (.inr true)
  return (first, second)

example : runWithStatefulSigner (spec := ambient) (S := ℕ) (M := Bool)
    (fun n _ => pure (n, n + 1)) 0 twice = pure (((0, 1), [⟨true, 0⟩, ⟨true, 1⟩]), 2) := by
  simp [twice, runWithStatefulSigner, runWithLoggedOracle_bind, runWithLoggedOracle_map,
    runWithLoggedOracle_query_inr]

example : twice.IsChargeBound charge (0, 2) := by
  exact ⟨by decide, fun _ => ⟨by decide, fun _ => le_rfl⟩⟩

/-- A stateful signer can pay up to `d` hashes on each invocation. The client pays for
its own hashes once and for the signer's calls at that rate, with private draws free. -/
example (A : OracleComp client Bool) (s : ℕ)
    (step : ℕ → Bool → OracleComp ambient (ℕ × ℕ))
    (qh qs d : ℕ) (h : A.IsChargeBound charge (qh, qs))
    (hs : ∀ st m, (step st m).IsQueryBoundP (·.isRight) d) :
    (runWithStatefulSigner step s A).IsQueryBoundP (·.isRight) (qh + qs * d) := by
  have pair := PFunctor.FreeM.isChargeBound_prod_iff.mp h
  have priced := pair.1.add (pair.2.nsmul d)
  rw [Nat.mul_comm qs]
  refine isChargeBound_runWithStatefulSigner (price := fun _ => d) s ?_ hs
  refine priced.mono_charge ?_
  rintro ((t | t) | t) <;> simp

/-- One hash per signature, plus the client's own query. -/
def hashStep (n : ℕ) (m : Bool) : OracleComp ambient (ℕ × ℕ) := do
  let _ ← ambient.query (.inr m)
  return (n, n + 1)

example :
    (statefulTranscriptExperiment (spec := ambient) (pure ((), 0)) (fun _ => hashStep)
      (fun _ m _ => ambient.query (.inr m))
      (fun _ => do
        let m ← client.query (.inl (.inr true))
        let sig ← client.query (.inr m)
        return (m, sig))).IsQueryBoundP (·.isRight) (0 + 2 + 1) := by
  refine isChargeBound_statefulTranscriptExperiment (price := fun _ => 1)
    (g := 0) (b := 2) (v := 1) (PFunctor.FreeM.isChargeBound_pure _) ?_ ?_ ?_
  · exact fun _ => ⟨by decide, fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩
  · exact fun _ _ _ => ⟨le_rfl, fun _ => le_rfl⟩
  · exact fun _ _ _ => ⟨le_rfl, fun _ => le_rfl⟩

end VCVioTest.StatefulSigning
