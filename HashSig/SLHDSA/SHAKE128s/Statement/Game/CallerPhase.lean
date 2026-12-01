/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Statement.Game.QueryBudget

/-!
# Caller tags in a classical signing phase

Direct raw queries and the signer's internal reads can use different ports while sharing
one oracle table. Erasing the caller tags recovers the ordinary counted signing phase.
The direct budget follows the adversary's syntax and leaves the signer's queries free.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.Game

variable {Output PK SK α : Type}

/-- The adversary phase with separate addressing for direct and signing reads. -/
abbrev CallerWorld (Output : Type) := World Output + (Bytes →ₒ Output)

/-- Tag the raw reads in an honest signing computation. Coins stay on the uniform port. -/
def signCalls : QueryImpl (World Output) (OracleComp (CallerWorld Output)) where
  toFun
    | .inl n => liftM ((CallerWorld Output).query (.inl (.inl n)))
    | .inr x => liftM ((CallerWorld Output).query (.inr x))

/-- Interpret both origins using the same raw oracle. -/
def sharedCalls : QueryImpl (CallerWorld Output) (OracleComp (World Output)) where
  toFun
    | .inl q => liftM ((World Output).query q)
    | .inr x => liftM ((World Output).query (.inr x))

/-- A signing coin stays on the shared uniform port. -/
@[simp] theorem signCalls_inl (n : ℕ) :
    signCalls (Output := Output) (.inl n) =
      liftM ((CallerWorld Output).query (.inl (.inl n))) := by rfl

/-- A raw signing query uses the signing caller port. -/
@[simp] theorem signCalls_inr (input : Bytes) :
    signCalls (Output := Output) (.inr input) =
      liftM ((CallerWorld Output).query (.inr input)) := by rfl

/-- A shared coin or direct hash query keeps its original input. -/
@[simp] theorem sharedCalls_inl (input : (World Output).Domain) :
    sharedCalls (Output := Output) (.inl input) =
      liftM ((World Output).query input) := by rfl

/-- A signing-caller query reaches the same raw oracle as a direct query. -/
@[simp] theorem sharedCalls_inr (input : Bytes) :
    sharedCalls (Output := Output) (.inr input) =
      liftM ((World Output).query (.inr input)) := by rfl

/-- Charge a raw hash call only when the adversary made it directly. -/
@[expose] def isDirectCall : (ℕ ⊕ Bytes) ⊕ Bytes → Prop
  | .inl (.inr _) => True
  | _ => False

instance (q : (ℕ ⊕ Bytes) ⊕ Bytes) : Decidable (isDirectCall q) :=
  match q with
  | .inl (.inl _) => isFalse id
  | .inl (.inr _) => isTrue trivial
  | .inr _ => isFalse id

/-- Retain the complete signing log while tagging direct and signing hash reads separately. -/
noncomputable def runPhaseWithCallers (scheme : ExternalScheme Output PK SK) (sk : SK)
    (p : OracleComp (World Output + SigningSpec) α) (signed : SigningLog) :
    OracleComp (CallerWorld Output) ((α × Counts) × SigningLog) :=
  OracleComp.construct
    (fun a log => pure ((a, 0), log))
    (fun q _ descend log => match q with
      | .inl raw => do
        let answer ← liftM ((CallerWorld Output).query (.inl raw))
        (fun z => ((z.1.1, Counts.single .hash (hashCost (Output := Output) raw) + z.1.2),
          z.2)) <$> descend answer log
      | .inr msg => do
        let answer ← simulateQ signCalls (scheme.sign sk msg)
        (fun z => ((z.1.1, Counts.single .signing 1 + z.1.2), z.2)) <$>
          descend answer (log ++ [⟨msg, answer⟩]))
    p signed

private theorem runPhaseWithCallers_world
    (scheme : ExternalScheme Output PK SK) (sk : SK) (q : (World Output).Domain)
    (next : (World Output).Range q → OracleComp (World Output + SigningSpec) α)
    (signed : SigningLog) :
    runPhaseWithCallers scheme sk
      (liftM ((World Output + SigningSpec).query (.inl q)) >>= next) signed = (do
        let answer ← liftM ((CallerWorld Output).query (.inl q))
        (fun z => ((z.1.1, Counts.single .hash (hashCost (Output := Output) q) + z.1.2),
          z.2)) <$> runPhaseWithCallers scheme sk (next answer) signed) := rfl

private theorem runPhaseWithCallers_sign
    (scheme : ExternalScheme Output PK SK) (sk : SK) (msg : Message)
    (next : Option Bytes → OracleComp (World Output + SigningSpec) α)
    (signed : SigningLog) :
    runPhaseWithCallers scheme sk
      (liftM ((World Output + SigningSpec).query (.inr msg)) >>= next) signed = (do
        let answer ← simulateQ signCalls (scheme.sign sk msg)
        (fun z => ((z.1.1, Counts.single .signing 1 + z.1.2), z.2)) <$>
          runPhaseWithCallers scheme sk (next answer) (signed ++ [⟨msg, answer⟩])) := rfl

/-- Erasing the signing tags recovers the original oracle computation. -/
@[simp] theorem simulateQ_sharedCalls_signCalls (p : OracleComp (World Output) α) :
    simulateQ sharedCalls (simulateQ signCalls p) = p := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind q next ih =>
    cases q <;> simp only [simulateQ_bind, simulateQ_spec_query, ih] <;> rfl

/-- Combining the ports restores the original signing phase, including its counts and log. -/
theorem simulateQ_sharedCalls_runPhaseWithCallers
    (scheme : ExternalScheme Output PK SK) (sk : SK)
    (p : OracleComp (World Output + SigningSpec) α) (signed : SigningLog) :
    simulateQ sharedCalls (runPhaseWithCallers scheme sk p signed) =
      runPhase scheme sk p signed := by
  induction p using OracleComp.inductionOn generalizing signed with
  | pure a => simp [runPhaseWithCallers]
  | query_bind q next ih =>
    cases q with
    | inl q =>
      rw [runPhase_query_bind_world, runPhaseWithCallers_world]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_map, ih]
      simp only [map_eq_bind_pure_comp, Function.comp_def]
      rfl
    | inr msg =>
      rw [runPhase_query_bind_sign, runPhaseWithCallers_sign]
      simp [simulateQ_bind, ih]

private theorem isQueryBoundP_signCalls (p : OracleComp (World Output) α) :
    IsQueryBoundP (simulateQ signCalls p) isDirectCall 0 := by
  induction p using OracleComp.inductionOn with
  | pure => simp
  | query_bind q next ih =>
    cases q <;>
      simpa [signCalls, isDirectCall, simulateQ_bind, simulateQ_spec_query,
        isQueryBoundP_query_bind_iff] using ih

/-- Expanding the signer preserves the adversary’s syntactic direct-call upper bound. -/
theorem isQueryBoundP_runPhaseWithCallers
    (scheme : ExternalScheme Output PK SK) (sk : SK)
    (p : OracleComp (World Output + SigningSpec) α) (signed : SigningLog) {q : ℕ}
    (hq : IsQueryBoundP p (SignatureAlg.IsHashQuery (hs := Bytes →ₒ Output)
      (M := Message) (S := Option Bytes)) q) :
    IsQueryBoundP (runPhaseWithCallers scheme sk p signed) isDirectCall q := by
  induction p using OracleComp.inductionOn generalizing q signed with
  | pure a => simp [runPhaseWithCallers]
  | query_bind i next ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    cases i with
    | inl w =>
      rw [runPhaseWithCallers_world, isQueryBoundP_query_bind_iff]
      cases w with
      | inl n =>
        simp only [isDirectCall, not_false_eq_true, true_or, ↓reduceIte] at *
        refine ⟨trivial, fun y => (isQueryBoundP_map_iff ..).2 (ih y signed ?_)⟩
        simpa [SignatureAlg.IsHashQuery] using hq.2 y
      | inr x =>
        refine ⟨by simpa [isDirectCall, SignatureAlg.IsHashQuery] using hq.1, fun y => ?_⟩
        exact (isQueryBoundP_map_iff ..).2
          (ih y signed (by simpa [isDirectCall, SignatureAlg.IsHashQuery] using hq.2 y))
    | inr msg =>
      rw [runPhaseWithCallers_sign]
      suffices IsQueryBoundP (_ >>= _) isDirectCall (0 + q) by simpa
      apply isQueryBoundP_bind (isQueryBoundP_signCalls _)
      intro y _
      exact (isQueryBoundP_map_iff ..).2
        (ih y _ (by simpa [SignatureAlg.IsHashQuery] using hq.2 y))

end SLHDSA.SHAKE128s.Game
