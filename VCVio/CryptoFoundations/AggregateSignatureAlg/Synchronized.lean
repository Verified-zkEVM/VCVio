/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.AggregateSignatureAlg
public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-! # Synchronized aggregate signatures in the certified-key model

Messages carry a period. An adversary receives one honest public key and supplies the secret
keys and messages of its co-signers, placed before and after the honest key, so the honest key
may sit anywhere in the verified list. Success requires a fresh honest message, aggregate
verification, and at most one signing request per period in the entire signing log. The latter
is a winning condition, not an adversary restriction. The experiment follows the certified-key
setting of Ahn, Green and Hohenberger, *Synchronized aggregate signatures* (CCS 2010).

`AggregateSignatureAlg` carries no key-derivation field. The experiment takes one as an argument,
and means certified-key security only when that argument is the scheme's own derivation.

The once-per-period condition is the guard of the single-signer signing oracle
`SyncSignatureAlg.signingKernelOracle` read on the whole trace:
`allEpochsFresh_emptyHistory_iff_onePerPeriod` proves that from empty history every request of a
trace reaches an unused epoch exactly when its periods are distinct, and
`allEpochsFresh_iff_onePerPeriod_and_unused` gives the form for any initial history.
-/

public section

universe u

open OracleComp OracleSpec
open scoped ENNReal

namespace AggregateSignatureAlg.Synchronized

/-- The target period and message; the certified co-signers' secret keys and messages before and
after the honest key in the verified list; and the aggregate. -/
abbrev Forgery (Period M SK S : Type) := (Period × M) × (List (SK × M) × List (SK × M)) × S

/-- No two signing occurrences use the same period, including identical repeated requests. -/
@[expose] def OnePerPeriod {Period M : Type} (signed : List (Period × M)) : Prop :=
  (signed.map Prod.fst).Nodup

/-- Period equality decides whether the complete signing log respects synchronization. -/
instance {Period M : Type} [DecidableEq Period] (signed : List (Period × M)) :
    Decidable (OnePerPeriod signed) := inferInstanceAs (Decidable (signed.map Prod.fst).Nodup)

/-- The guarded signer accepts each request exactly when its period occurs once in the trace
and was unused in the initial history. A callback returning `none` still occupies its period. -/
theorem allEpochsFresh_iff_onePerPeriod_and_unused {E M S : Type} [DecidableEq E]
    (history : SyncSignatureAlg.History E M S) (log : List ((E × M) × Option S)) :
    SyncSignatureAlg.AllEpochsFresh history log ↔ OnePerPeriod (log.map Prod.fst) ∧
      ∀ entry ∈ log, history entry.1.1 = none := by
  induction log generalizing history with
  | nil => simp [SyncSignatureAlg.AllEpochsFresh, OnePerPeriod]
  | cons entry rest ih =>
    obtain ⟨⟨ep, msg⟩, answer⟩ := entry
    by_cases h : history ep = none
    · have hnext (e : E) : SyncSignatureAlg.record history ep msg answer e = none ↔
          e ≠ ep ∧ history e = none := by
        by_cases he : e = ep
        · subst e
          simp [SyncSignatureAlg.record_unused history ep msg answer h]
        · rw [SyncSignatureAlg.record_other history ep e msg answer he]
          simp [he]
      simp only [SyncSignatureAlg.AllEpochsFresh, h, true_and, ih, OnePerPeriod, List.map_cons,
        List.nodup_cons, List.forall_mem_cons, hnext]
      simp only [List.mem_map, not_exists, not_and, Prod.exists] at *
      grind
    · simp [SyncSignatureAlg.AllEpochsFresh, h]

/-- Starting with empty history, the signing-oracle guard on the whole trace is exactly the
aggregate experiment's once-per-period condition on the requests. -/
theorem allEpochsFresh_emptyHistory_iff_onePerPeriod {E M S : Type} [DecidableEq E]
    (log : List ((E × M) × Option S)) :
    SyncSignatureAlg.AllEpochsFresh SyncSignatureAlg.emptyHistory log ↔
      OnePerPeriod (log.map Prod.fst) := by
  simp [allEpochsFresh_iff_onePerPeriod_and_unused, SyncSignatureAlg.emptyHistory]

/-- A certified-key adversary with ambient oracle access and an honest signing oracle. -/
structure UnforgeableAdversary {ι : Type u} {spec : OracleSpec ι} {Period M PK SK S : Type}
    (_sigAlg : AggregateSignatureAlg (OracleComp spec) (Period × M) PK SK S) where
  /-- Return the target, the certified co-signers and the aggregate after receiving the honest
  public key. -/
  main (pk : PK) : OracleComp (spec + ((Period × M) →ₒ S)) (Forgery Period M SK S)

open scoped Classical in
/-- The synchronized winning bit: freshness, one signing occurrence per period, and validity. -/
@[expose] noncomputable def winningEvent {Period M S : Type}
    (target : Period × M) (log : QueryLog ((Period × M) →ₒ S)) (verified : Bool) : Bool :=
  !log.wasQueried target && decide (OnePerPeriod (log.map Sigma.fst)) && verified

/-- Repeating a signing period makes the synchronized winning bit false regardless of validity. -/
theorem winningEvent_eq_false_of_not_onePerPeriod {Period M S : Type}
    (target : Period × M) (log : QueryLog ((Period × M) →ₒ S)) (verified : Bool)
    (h : ¬OnePerPeriod (log.map Sigma.fst)) : winningEvent target log verified = false := by
  simp [winningEvent, h]

open scoped Classical in
/-- Certified-key synchronized unforgeability. Every co-signer uses the target period and a
public key derived from its supplied secret key, and the honest key sits between the co-signers
the adversary places before and after it. Signing and verification share ambient oracles.

The experiment means certified-key security only when `publicKeyOf` is the scheme's own key
derivation, so that `publicKeyOf sk = pk` for every key pair `sigAlg.keygen` can return; with any
other map the co-signers' keys are not the ones their secret keys certify. -/
@[expose] noncomputable def unforgeableExperiment
    {ι : Type u} {spec : OracleSpec ι} {Period M PK SK S : Type}
    {sigAlg : AggregateSignatureAlg (OracleComp spec) (Period × M) PK SK S}
    (publicKeyOf : SK → PK) (adv : UnforgeableAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((target, (before, after), aggregate), log) ←
    sigAlg.toSignatureAlg.runWithSigningOracle pk sk (adv.main pk)
  let certify := fun p : SK × M => (publicKeyOf p.1, (target.1, p.2))
  let verified ← sigAlg.aggregateVerify
    (before.map certify ++ (pk, target) :: after.map certify) aggregate
  return winningEvent target log verified

/-- Success probability under a supplied runtime; a random-oracle runtime shares its cache
across key generation, the adversary, signing, and final aggregate verification. -/
@[expose] noncomputable def unforgeableAdvantage
    {ι : Type u} {spec : OracleSpec ι} {Period M PK SK S : Type}
    {sigAlg : AggregateSignatureAlg (OracleComp spec) (Period × M) PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (publicKeyOf : SK → PK)
    (adv : UnforgeableAdversary sigAlg) : ℝ≥0∞ :=
  runtime.evalDist (unforgeableExperiment publicKeyOf adv) {true}

end AggregateSignatureAlg.Synchronized
