/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime
import all HashSig.SLHDSA.SHAKE128s.Quantum.Runtime
import HashSig.SLHDSA.SHAKE128s.Bridge.Wire.Equality
import HashSig.SLHDSA.SHAKE128s.Statement.Game.CompleteBudget

/-!
# Physical query cost of the compiled signature experiment

A direct call spends one point. A signing request spends the signer's internal raw hash
cost. Key generation and final verification each run once.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.QuantumGame.Runtime

variable {PK SK : Type} (scheme : Game.ExternalScheme FIPS205.Answer PK SK)

/-- A pathwise bound on raw SHAKE calls, with private coin draws free. -/
abbrev HashBound {α : Type} (p : OracleComp (Game.World FIPS205.Answer) α) (q : ℕ) :=
  IsQueryBoundP p (fun i => i.isRight) q

private theorem hashBound_count {α : Type} {p : OracleComp (Game.World FIPS205.Answer) α}
    {q : ℕ} (h : HashBound p q) : HashBound (Game.countAllHashes p) q :=
  (isQueryBoundP_iff_of_map_eq (Game.fst_map_countAllHashes p)).2 h

private theorem hashBound_return {α β : Type} {p : OracleComp (Game.World FIPS205.Answer) α}
    {q : ℕ} (h : HashBound p q) (f : α → β) :
    HashBound (p >>= fun x => pure (f x)) q := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    (isQueryBoundP_map_iff (p := fun i => i.isRight) p f q).2 h

/-- A classical adversary block using at most `q` direct hashes and `s` requests spends at
most `q + s * c` raw hash calls when each honest signature costs at most `c`. -/
theorem hashBound_runPhase {α : Type} (sk : SK) (c : ℕ)
    (hsign : ∀ msg, HashBound (scheme.sign sk msg) c)
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α) (log : Game.SigningLog)
    {q s : ℕ}
    (hq : IsQueryBoundP p (SignatureAlg.IsHashQuery (hs := Bytes →ₒ FIPS205.Answer)
      (M := Message) (S := Option Bytes)) q)
    (hs : IsQueryBoundP p (SignatureAlg.IsSignQuery (hs := Bytes →ₒ FIPS205.Answer)
      (M := Message) (S := Option Bytes)) s) :
    HashBound (Game.runPhase scheme sk p log) (q + s * c) := by
  induction p using OracleComp.inductionOn generalizing q s log with
  | pure a => simp [HashBound]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq hs
    rcases t with (n | x) | msg
    · rw [Game.runPhase_query_bind_world]
      apply (isQueryBoundP_query_bind_iff ..).2
      refine ⟨by simp, fun y => ?_⟩
      apply hashBound_return
      exact ih y log (by simpa [SignatureAlg.IsHashQuery] using hq.2 y)
        (by simpa [SignatureAlg.IsSignQuery] using hs.2 y)
    · rw [Game.runPhase_query_bind_world]
      apply (isQueryBoundP_query_bind_iff ..).2
      have hpos : 0 < q := by simpa [SignatureAlg.IsHashQuery] using hq.1
      refine ⟨by simp; omega, fun y => ?_⟩
      simp only [Sum.isRight_inr, ite_true]
      rw [show q + s * c - 1 = (q - 1) + s * c by omega]
      apply hashBound_return
      exact ih y log (by simpa [SignatureAlg.IsHashQuery] using hq.2 y)
        (by simpa [SignatureAlg.IsSignQuery] using hs.2 y)
    · rw [Game.runPhase_query_bind_sign]
      have hpos : 0 < s := by simpa [SignatureAlg.IsSignQuery] using hs.1
      have heq : q + s * c = c + (q + (s - 1) * c) := by
        cases s with
        | zero => omega
        | succ s => simp [Nat.succ_mul]; omega
      rw [heq]
      apply isQueryBoundP_bind (hsign msg)
      intro y _
      apply hashBound_return
      exact ih y _ (by simpa [SignatureAlg.IsHashQuery] using hq.2 y)
        (by simpa [SignatureAlg.IsSignQuery] using hs.2 y)

variable {B : ℕ} {E : QReg}
attribute [local instance] answerXorGroup

private theorem program_budget {D : Finset Bytes} (covers : ∀ x : Address B, x.bytes ∈ D)
    (keys : SK × PK) (kg c v : ℕ) (hsign : ∀ msg, HashBound (scheme.sign keys.1 msg) c)
    (hverify : ∀ msg sig, HashBound (scheme.verify keys.2 msg sig) v)
    (p : Program B E) (log : Game.SigningLog) (counts : Game.Counts) (total : ℕ)
    {q s : ℕ} (hp : p.Within q s) :
    (programWith scheme (fun t => AdditiveOracle.phase (address D covers) _ t)
      (windowCall D covers E) keys kg p log counts total).IsQueryBound
        fun _ => q + s * c + v := by
  induction p generalizing q s log counts total with
  | finish g =>
    rw [programWith]
    have hv := (isQueryBoundP_iff_of_map_eq
      (Bridge.fst_map_countQueries (fun i => Game.Counts.single .verification (Game.hashCost i))
        (scheme.verify keys.2 g.message g.signature))).2 (hverify g.message g.signature)
    refine (QuantumComp₂.isQueryBound_bind (AdditiveOracle.isQueryBound_phase _ _ _
      (hashBound_count hv)) (fun z => QuantumComp₂.isQueryBound_pure _ (fun _ => 0))).mono ?_
    intro i; change v + 0 ≤ q + s * c + v; omega
  | block calls fits next ih =>
    obtain ⟨d, hd, n, hn, hhash, hreq, hnext⟩ := hp
    rw [programWith]
    refine (QuantumComp₂.isQueryBound_bind (AdditiveOracle.isQueryBound_phase _ _ _
      (hashBound_count (hashBound_runPhase scheme keys.1 c hsign calls log hhash hreq)))
      (fun z => ih z.1.1.1 _ _ _ (hnext z.1.1.1))).mono ?_
    intro i
    change d + n * c + ((q - d) + (s - n) * c + v) ≤ q + s * c + v
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right c hn
    omega
  | hash next ih =>
    obtain ⟨hpos, hk⟩ := hp
    rw [programWith]
    refine (QuantumComp₂.isQueryBound_bind (windowCall_budget D covers E)
      (fun _ => ih _ _ _ hk)).mono ?_
    intro i; change 1 + (q - 1 + s * c + v) ≤ q + s * c + v; omega
  | act op next ih =>
    rw [programWith]
    apply (QComp.isQueryBound_act_bind_iff ..).2
    exact fun i => ih i _ _ _ (hp i)

/-- The single physical port pays separately for key generation, direct calls, internal
signer hashes and verification. The two adversary caps are those of the source program. -/
theorem compile_budget (adv : Adversary B E PK) (q s k c v : ℕ)
    (hadv : ∀ pk, (adv.main pk).Within q s)
    (hkey : HashBound scheme.keygen k) (hsign : ∀ sk msg, HashBound (scheme.sign sk msg) c)
    (hverify : ∀ pk msg sig, HashBound (scheme.verify pk msg sig) v) :
    (compile scheme adv).IsQueryBound fun _ => k + (q + s * c + v) := by
  unfold compile experimentWith
  exact QuantumComp₂.isQueryBound_bind
    (AdditiveOracle.isQueryBound_phase _ _ _ (hashBound_count hkey))
    (fun z => program_budget scheme _ z.1 z.2 c v (hsign _) (hverify _)
      (adv.main z.1.2) [] 0 0 (hadv z.1.2))

end SLHDSA.SHAKE128s.QuantumGame.Runtime
