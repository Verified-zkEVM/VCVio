/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.SourcePartition

/-!
# The four sources of a strong forgery: examples

On the height-three interval `[3, 4]`, with a hash that is constant below the root, each test
fixes a forgery and reads off which of the four events holds: an active forgery that matches the
key, active forgeries that differ in the endpoint vector or in the path, inactive forgeries at a
frontier leaf and under a pair node, and inactive forgeries whose digest is not the filler. A
failed encoding, a forgery that recovers another root, and a replay of a signature the oracle
returned satisfy none of the four.
-/

public section

namespace GXMSS.IntervalSourcePartitionTest

open GXMSS GXMSS.IntervalMerkle GXMSS.Interval GXMSS.Interval.Filler
open GXMSS.Interval.Unforgeability SyncSignatureAlg OracleSpec OracleComp

/-- Active epochs three and four. -/
def middle : Interval 3 := ⟨3, 4, by decide⟩

inductive TestInput where
  | digest : Bool → TestInput
  | pair : Bool × Bool → TestInput
  | vector : (Fin 1 → Bool) → TestInput

inductive TestTweak where
  | chain : Fin 8 × Fin 1 × Fin 1 → TestTweak
  | tree : Fin 4 × Fin 8 → TestTweak
  deriving DecidableEq

/-- A hash that returns the left input at the root and `false` everywhere else, so that an
opening recovers the root `false` unless it enters the root from the left with `true`. -/
def testHash : HashInstance Unit TestTweak TestInput Bool 3 1 1 where
  thf := ⟨pure (), fun _ t x => match t, x with
    | .tree (z, _), .pair (l, _) => decide (z.val = 3) && l
    | _, _ => false⟩
  digestInput := ⟨TestInput.digest, by intro a b hab; cases hab; rfl⟩
  pairInput := ⟨TestInput.pair, by intro a b hab; cases hab; rfl⟩
  vectorInput := ⟨TestInput.vector, by intro a b hab; cases hab; rfl⟩
  tweak := ⟨Sum.elim TestTweak.chain TestTweak.tree,
    Function.Injective.sumElim (by intro a b hab; cases hab; rfl) (by intro a b hab; cases hab; rfl)
      (by intro c t heq; cases heq)⟩

/-- The top word: verification applies no chain step to the signature value. -/
def word : IncomparableEncoding.Codeword 1 2 := fun _ => 1

/-- The message `true` encodes to the one word; the message `false` fails to encode. -/
def testEncoding : IncomparableEncoding Unit Bool Unit (Fin 8) 1 2 where
  code := {word}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  encode _ msg _ _ := if msg then some word else none
  mem_code_of_encode_eq_some := by
    intro _ msg _ _ x hx
    cases msg <;> simp_all [eq_comm]

def starts : Fin 8 → Fin 1 → Bool := fun _ _ => false

def fillers (value : Bool) : Fillers middle Bool := fun _ => value

def signature (vectorValue pathValue : Bool) : GXMSS.Signature Unit Bool 3 1 :=
  ⟨(), fun _ => vectorValue, fun _ => pathValue⟩

instance signatureEquality : DecidableEq (GXMSS.Signature Unit Bool 3 1) := fun a b =>
  if h : (a.randomizer, a.ots, a.path) = (b.randomizer, b.ots, b.path) then
    isTrue (by cases a; cases b; simpa only [Prod.mk.injEq, GXMSS.Signature.mk.injEq] using h)
  else isFalse (by intro hab; subst b; exact h rfl)

/-- Which of the four events hold for a forgery at the key with constant fillers: active
matching, Merkle obstruction, opening of a frontier leaf, opening of a pair node. -/
noncomputable def branchBits (fillerValue : Bool) (e : Fin 8) (msg : Bool)
    (sig : GXMSS.Signature Unit Bool 3 1)
    (history : History (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) := emptyHistory) :
    Bool × Bool × Bool × Bool :=
  let keys := GXMSS.Interval.intervalKeys testHash middle () starts (fillers fillerValue)
  let out : ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
    (GXMSS.Signature Unit Bool 3 1) := (keys.1, (e, msg, sig), history)
  (activeMatchingEvent testHash testEncoding 0 middle keys.2 out,
    merkleObstructionEvent testHash testEncoding 0 middle keys.2 out,
    openingEvent testHash testEncoding 0 middle .endpointVector () (fillers fillerValue) out,
    openingEvent testHash testEncoding 0 middle .childPair () (fillers fillerValue) out)

/-- At an active epoch, the key's endpoint vector and path. -/
example : branchBits false 3 true (signature false false) = (true, false, false, false) := by
  decide

/-- At an active epoch, another endpoint vector that still verifies. -/
example : branchBits false 3 true (signature true false) = (false, true, false, false) := by
  decide

/-- At an active epoch, another path that still verifies. -/
example : branchBits false 3 true (signature false true) = (false, true, false, false) := by
  decide

/-- At the frontier leaf five, the opening reaches the filler. -/
example : branchBits false 5 true (signature false false) = (false, false, true, false) := by
  decide

/-- Under the pair node `(1, 0)`, the opening reaches the filler. -/
example : branchBits false 0 true (signature false false) = (false, false, false, true) := by
  decide

/-- Under the pair node `(1, 0)`, the opening's digest is not the filler. -/
example : branchBits true 0 true (signature false false) = (false, true, false, false) := by
  decide

/-- Under the pair node `(1, 3)`. -/
example : branchBits false 7 true (signature false false) = (false, false, false, true) := by
  decide

/-- At the frontier leaf five, the leaf hash is not the filler. -/
example : branchBits true 5 true (signature false false) = (false, true, false, false) := by
  decide

/-- At the active epoch four the path enters the root from the right: with the key's path the
forgery matches, and with another top entry it recovers another root and does not verify. -/
example : branchBits false 4 true (signature false false) = (true, false, false, false) := by
  decide

example : branchBits false 4 true (signature false true) = (false, false, false, false) := by
  decide

/-- A message that fails to encode does not verify. -/
example (e : Fin 8) :
    branchBits false e false (signature false false) = (false, false, false, false) := by
  revert e
  decide

/-- A replay of the message and signature the oracle returned at the epoch is not fresh. -/
example (e : Fin 8) : branchBits false e true (signature false false)
    (Function.update emptyHistory e (some (true, some (signature false false)))) =
      (false, false, false, false) := by
  revert e
  decide

/-- A different signature on the message the oracle signed at the epoch is strongly fresh. -/
example : branchBits false 3 true (signature false false)
    (Function.update emptyHistory 3 (some (true, some (signature true false)))) =
      (true, false, false, false) := by
  decide

/-! ## The partition and the bound -/

/-- The pointwise partition at the key of the tests, for any forgery. -/
example (fillerValue : Bool) (e : Fin 8) (msg : Bool) (sig : GXMSS.Signature Unit Bool 3 1) :=
  strongValid_eq_source_partition testHash testEncoding 0 middle
    (GXMSS.Interval.intervalKeys testHash middle () starts (fillers fillerValue)).2
    ((GXMSS.Interval.intervalKeys testHash middle () starts (fillers fillerValue)).1, (e, msg, sig),
      emptyHistory) rfl

variable (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
  (GXMSS.Signature Unit Bool 3 1))

/-- One run of the interaction with its secret key. -/
noncomputable abbrev run (I : Interval 3) :=
  (GXMSS.Interval.intervalScheme testHash testEncoding 0 I).interactionWithSecretKey A

example : strongUnforgeableAdvantage (GXMSS.Interval.intervalScheme testHash testEncoding 0 middle)
      ProbCompRuntime.probComp A =
    Pr{let p ← run A middle}[activeMatchingEvent testHash testEncoding 0 middle p.1 p.2 = true] +
      Pr{let p ← run A middle}[
        merkleObstructionEvent testHash testEncoding 0 middle p.1 p.2 = true] +
      Pr{let p ← run A middle}[openingEvent testHash testEncoding 0 middle .endpointVector
        p.1.complete.seed p.1.fillers p.2 = true] +
      Pr{let p ← run A middle}[openingEvent testHash testEncoding 0 middle .childPair
        p.1.complete.seed p.1.fillers p.2 = true] :=
  strongUnforgeableAdvantage_eq_source_partition testHash testEncoding 0 middle A

/-- On the full interval the filler terms of the bound vanish. -/
example : strongUnforgeableAdvantage
      (GXMSS.Interval.intervalScheme testHash testEncoding 0 (Interval.full 3))
      ProbCompRuntime.probComp A ≤
    Pr{let p ← run A (Interval.full 3)}[
        activeMatchingEvent testHash testEncoding 0 (Interval.full 3) p.1 p.2 = true] +
      Pr{let p ← run A (Interval.full 3)}[
        merkleObstructionEvent testHash testEncoding 0 (Interval.full 3) p.1 p.2 = true] := by
  simpa using
    strongUnforgeableAdvantage_le_source_advantages testHash testEncoding 0 (Interval.full 3) A

end GXMSS.IntervalSourcePartitionTest
