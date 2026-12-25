/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.FillerGames
public import HashSig.GXMSS.Security.Interval.Auxiliary.FillerTargets
public import HashSig.GXMSS.Security.Interval.Auxiliary.Interaction

/-!
# Filler games: examples

On the height-three interval `[3, 4]`, whose frontier nodes are the leaves `2` and `5` and the
height-one nodes `0` and `3`, the tests check the order in which each family's targets are
registered, what `extractFillerOpening` returns for a forgery under a pair node and under a leaf
node and that it returns nothing for the other family, that the signing interaction records
refused requests, and that both advantages vanish on the full interval.
-/

public section

namespace GXMSS.IntervalFillerGamesTest

open GXMSS GXMSS.IntervalMerkle GXMSS.Interval GXMSS.Interval.Filler SyncSignatureAlg
open OracleSpec OracleComp

/-- Active epochs three and four. -/
def middle : NonemptyInterval (Fin (2 ^ 3)) := ⟨(3, 4), by decide⟩

def vector2 : Target .endpointVector middle := ⟨⟨(0, 2), by decide⟩, by decide⟩

def vector5 : Target .endpointVector middle := ⟨⟨(0, 5), by decide⟩, by decide⟩

def pair0 : Target .childPair middle := ⟨⟨(1, 0), by decide⟩, by decide⟩

def pair3 : Target .childPair middle := ⟨⟨(1, 3), by decide⟩, by decide⟩

/-! ## The order of registration -/

theorem vector_targets : targetList .endpointVector middle = [vector2, vector5] :=
  targetList_eq_of_pairwise_lt _ _ _ (by decide) (by decide)

theorem pair_targets : targetList .childPair middle = [pair0, pair3] :=
  targetList_eq_of_pairwise_lt _ _ _ (by decide) (by decide)

example : targetIndex pair3 = 1 := by rw [targetIndex, pair_targets]; decide

example : targetIndex vector2 = 0 := by rw [targetIndex, vector_targets]; decide

/-- `simp` closes the goal at the full interval at a literal height, where it first normalises the
`2 ^ 0` in the type of `⊤`; this fails if `targetList_full` stops matching there. -/
example (f : Family) : targetList f (⊤ : NonemptyInterval (Fin (2 ^ 0))) = [] := by simp

/-- With only the last epoch active, the pair nodes are `(1, 2)` and `(2, 0)`: the lower height
comes first although its index is larger. -/
example :
    (targetList .childPair (⟨(7, 7), by decide⟩ : NonemptyInterval (Fin (2 ^ 3)))).map address =
    [(1, 2), (2, 0)] := by
  rw [targetList_eq_of_pairwise_lt _ _
    [⟨⟨(1, 2), by decide⟩, by decide⟩, ⟨⟨(2, 0), by decide⟩, by decide⟩] (by decide) (by decide)]
  rfl

/-! ## What a forgery opens -/

inductive TestInput where
  | digest : Bool → TestInput
  | pair : Bool × Bool → TestInput
  | vector : (Fin 1 → Bool) → TestInput

inductive TestTweak where
  | chain : Fin 8 × Fin 1 × Fin 1 → TestTweak
  | tree : Fin 4 × Fin 8 → TestTweak
  deriving DecidableEq

/-- A hash whose value is `true` at tree tweaks of height one and `false` elsewhere. -/
def testHash : HashInstance Unit TestTweak TestInput Bool 3 1 1 where
  thf := ⟨pure (), fun _ t _ => match t with
    | .tree (z, _) => decide (z.val = 1)
    | .chain _ => false⟩
  digestInput := ⟨TestInput.digest, by intro a b hab; cases hab; rfl⟩
  pairInput := ⟨TestInput.pair, by intro a b hab; cases hab; rfl⟩
  vectorInput := ⟨TestInput.vector, by intro a b hab; cases hab; rfl⟩
  tweak := ⟨Sum.elim TestTweak.chain TestTweak.tree,
    Function.Injective.sumElim (by intro a b hab; cases hab; rfl) (by intro a b hab; cases hab; rfl)
      (by intro c t heq; cases heq)⟩

def word : IncomparableEncoding.Codeword 1 2 := fun _ => 0

/-- Every message encodes to the one word. -/
def testEncoding : IncomparableEncoding Unit Bool Unit (Fin 8) 1 2 where
  code := {word}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  encode _ _ _ _ := some word
  mem_code_of_encode_eq_some := by
    intro _ _ _ _ x hx
    cases Option.some.inj hx
    rfl

def starts : Fin 8 → Fin 1 → Bool := fun _ _ => false

/-- Fillers that agree with the hash: `true` at the pair nodes and `false` at the leaves. -/
def fillers : Fillers middle Bool := fun node => decide (node.val.1.val = 1)

def testSignature : GXMSS.Signature Unit Bool 3 1 := ⟨(), fun _ => false, fun _ => false⟩

/-- A forger that asks for signatures at the inactive epoch two and the active epoch three, twice
each, and then forges at epoch `e`. Its message records whether all four requests were refused. -/
def requests (e : Fin 8) :
    UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1) where
  forge _ := do
    let first ← liftM ((unifSpec + signingSpec (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1)).query (.inr (2, false)))
    let repeated ← liftM ((unifSpec + signingSpec (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1)).query (.inr (2, true)))
    let exhausted ← liftM ((unifSpec + signingSpec (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1)).query (.inr (3, false)))
    let repeatedExhausted ← liftM ((unifSpec + signingSpec (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1)).query (.inr (3, true)))
    pure (e, first.isNone && repeated.isNone && exhausted.isNone && repeatedExhausted.isNone,
      testSignature)

def expectedHistory : History (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) :=
  Function.update (Function.update emptyHistory 2 (some (false, none))) 3 (some (false, none))

def expectedView (e : Fin 8) :
    ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) :=
  ((GXMSS.Interval.intervalKeys testHash middle () starts fillers).1, (e, true, testSignature),
    expectedHistory)

/-- With retry budget zero every request is refused. The history keeps the first request at each
epoch and is not overwritten by the second. -/
theorem adaptive_failure_view (e : Fin 8) :
    viewFromKeys testHash testEncoding 0 middle (requests e) () starts fillers =
      pure (expectedView e) := by
  rfl

noncomputable instance signatureEquality : DecidableEq (GXMSS.Signature Unit Bool 3 1) :=
  Classical.decEq _

/-- Epoch zero lies under the pair node `(1, 0)`: the forgery opens it with a pair. -/
example : extractFillerOpening testHash testEncoding 0 middle .childPair () fillers
    (expectedView 0) = some (pair0, (false, false)) := by rfl

/-- Epoch five is itself a frontier leaf: the forgery opens it with its endpoint vector. -/
example : extractFillerOpening testHash testEncoding 0 middle .endpointVector () fillers
    (expectedView 5) = some (vector5, fun _ => false) := by rfl

/-- Epoch two, where the forger's signing request was refused, is the other frontier leaf. -/
example : (extractFillerOpening testHash testEncoding 0 middle .endpointVector () fillers
    (expectedView 2)).map Prod.fst = some vector2 := by rfl

/-- A forgery under a pair node opens nothing of the endpoint-vector family, and conversely. -/
example : openingEvent testHash testEncoding 0 middle .endpointVector () fillers
    (expectedView 0) = false := by rfl

example : openingEvent testHash testEncoding 0 middle .childPair () fillers
    (expectedView 5) = false := by rfl

/-- A forgery at an active epoch opens no filler. -/
example (f : Family) : openingEvent testHash testEncoding 0 middle f () fillers
    (expectedView 3) = false := by cases f <;> rfl

/-- A filler that the opening's digest does not equal is not opened. -/
example : openingEvent testHash testEncoding 0 middle .childPair () (fun _ => false)
    (expectedView 0) = false := by rfl

example : openingEvent testHash testEncoding 0 middle .endpointVector () (fun _ => true)
    (expectedView 5) = false := by rfl

/-- The input extracted from the forgery at epoch zero hashes to the filler of `pair0` under the
tweak of `pair0`; under a leaf's tweak the hash has the other value. -/
example : testHash.thf.eval () (tweak testHash vector2)
    (embed testHash .childPair (false, false)) ≠ fillers pair0.val := by decide


example : testHash.thf.eval () (tweak testHash pair0) (embed testHash .childPair (false, false)) =
    fillers pair0.val :=
  extractFillerOpening_sound testHash testEncoding 0 middle .childPair () fillers (expectedView 0)
    pair0 (false, false) rfl

/-! ## The bound and the full interval -/

/-- The bound for the forger above, for either family. -/
example (f : Family) :
    Pr{let p ←
        (GXMSS.Interval.intervalScheme testHash testEncoding 0 middle).interactionWithSecretKey
          (requests 0)}[
        openingEvent testHash testEncoding 0 middle f p.1.complete.seed p.1.fillers p.2 = true] ≤
      TweakableHash.SM_DT_UD_Advantage
          (udAdversary testHash testEncoding 0 middle (requests 0) f) +
        TweakableHash.SM_DT_PRE_Advantage
          (preAdversary testHash testEncoding 0 middle (requests 0) f) :=
  prEvent_openingEvent_le_advantages testHash testEncoding 0 middle (requests 0) f

example (f : Family) : TweakableHash.SM_DT_UD_Advantage
    (udAdversary testHash testEncoding 0 ⊤ (requests 0) f) = 0 :=
  udAdvantage_full testHash testEncoding 0 (requests 0) f

example (f : Family) : TweakableHash.SM_DT_PRE_Advantage
    (preAdversary testHash testEncoding 0 ⊤ (requests 0) f) = 0 :=
  preAdvantage_full testHash testEncoding 0 (requests 0) f

/-- On the full interval of height three `simp` finds no opening; these fail if
`extractFillerOpening_full` or `openingEvent_full` stops matching after `simp` normalises the
`2 ^ 3` in the type of `⊤`. -/
example (f : Family) (fillers : Fillers (⊤ : NonemptyInterval (Fin (2 ^ 3))) Bool) :
    extractFillerOpening testHash testEncoding 0 ⊤ f () fillers (expectedView 0) = none := by
  simp

example (f : Family) (fillers : Fillers (⊤ : NonemptyInterval (Fin (2 ^ 3))) Bool) :
    openingEvent testHash testEncoding 0 ⊤ f () fillers (expectedView 0) = false := by
  simp

end GXMSS.IntervalFillerGamesTest
