/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.Stateful
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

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

example (alg : SignatureAlg (OracleComp ambient) Bool Unit ℕ ℕ)
    (adv : UnforgeableAdversary alg) :
    UnforgeableTranscript.wins <$> unforgeableTranscriptExperiment adv =
      unforgeableExperiment adv :=
  map_wins_unforgeableTranscriptExperiment adv

example (alg : SignatureAlg (OracleComp ambient) Bool Unit ℕ ℕ)
    (adv : StrongUnforgeableAdversary alg) :
    UnforgeableTranscript.strongWins <$>
      unforgeableTranscriptExperiment adv.toUnforgeableAdversary =
      strongUnforgeableExperiment adv :=
  map_strongWins_unforgeableTranscriptExperiment adv

/-- A reply can depend on the private state even if the message repeats. -/
def twice : OracleComp client (ℕ × ℕ) := do
  let first ← client.query (.inr true)
  let second ← client.query (.inr true)
  return (first, second)

example : runWithStatefulSigner (spec := ambient) (S := ℕ) (M := Bool)
    (fun n _ => pure (n, n + 1)) 0 twice = pure ((0, 1), [⟨true, 0⟩, ⟨true, 1⟩]) := by
  simp [twice, runWithStatefulSigner, StateT.run'_eq, bind_assoc]

example : twice.IsChargeBound charge (0, 2) := by
  exact ⟨by decide, fun _ => ⟨by decide, fun _ => le_rfl⟩⟩

/-- A stateful signer can pay up to `d` hashes on each invocation. The client pays for
its own hashes once and for the signer's calls at that rate, with private draws free. -/
example {σ : Type} (A : OracleComp client Bool) (s : σ)
    (signer : QueryImpl (Bool →ₒ ℕ) (StateT σ (OracleComp ambient)))
    (qh qs d : ℕ) (h : A.IsChargeBound charge (qh, qs))
    (step : ∀ t st, ((signer t).run st).IsQueryBoundP (·.isRight) d) :
    ((simulateQ (ambient.passthrough + signer) A).run s).IsQueryBoundP (·.isRight)
      (qh + d * qs) := by
  have pair : A.IsChargeBound (fun t => (charge t).1) qh ∧
      A.IsChargeBound (fun t => (charge t).2) qs :=
    PFunctor.FreeM.isChargeBound_prod_iff.mp h
  have priced := pair.1.add (pair.2.nsmul d)
  simp only [smul_eq_mul, mul_zero, add_zero] at priced
  refine isQueryBoundP_run_simulateQ_of_isChargeBound ?_ priced s
  rintro ((n | t) | t) st
  · simp [QueryImpl.passthrough_add, charge]
  · simp [QueryImpl.passthrough_add, charge]
  · simpa [QueryImpl.passthrough_add, charge] using step t st

end VCVioTest.StatefulSigning
