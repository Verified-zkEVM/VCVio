/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.OracleComp.RandomOracle

/-!
# Repeated queries to the cached word oracle

A program asks the random oracle the same query twice and compares the answers. Lowered to words
and run against `cachedSamplerOracle`, it answers `true` with probability one, which the first
example derives from `evalDistEq_runState_cachedSamplerOracle`. The second example runs the same
lowered program against a word oracle that samples a fresh reply for every request, where `false`
has positive probability. The first example therefore fails if the cached sampler stops memoizing
its replies.
-/

public section

namespace VCVioFrontierTest.RandomOracle

open Cslib.Probability PFunctor OracleComp OracleSpec VCVioFrontier

/-- Queries are words and travel unchanged; a reply is one bit. -/
@[expose] def bitCodec : Cslib.OracleCodec Unit (List Bool) fun _ => Bool where
  encodeQuery w := ((), w)
  decodeQuery request := some request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp [eq_comm]
  encodeReply _ := ⟨fun b => [b], fun _ _ h => by simpa using h⟩

/-- A reply is read from its first bit. -/
@[expose] def readBit (_ : List Bool) (w : List Bool) : Bool := w.headD false

/-- A fresh reply is one uniform bit. -/
@[expose] def sampleBit : ProbComp (List Bool) := (fun b => [b]) <$> ($ᵗ Bool)

/-- Ask the random oracle `x` twice and compare the answers. -/
@[expose] def askTwice (x : List Bool) : OracleComp (unifSpec + (List Bool →ₒ Bool)) Bool := do
  let a ← query (spec := unifSpec + (List Bool →ₒ Bool)) (.inr x)
  let b ← query (spec := unifSpec + (List Bool →ₒ Bool)) (.inr x)
  pure (a == b)

/-- The lowered `askTwice x` run against the word oracle `O` from the empty cache. -/
@[expose] def wordRun (O : Unit × List Bool →
    StateT (List (List Bool × List Bool)) ProbComp (List Bool)) (x : List Bool) : ProbComp Bool :=
  Prod.fst <$> (Cslib.ProbOracleComp.runState
    (((askTwice x).mapLens (probOracleLens _ _)).mapLens
      (Lens.ofCodec bitCodec (fun _ => 1) readBit) : FunctionOracleComp Unit Bool) O :
        StateT (List (List Bool × List Bool)) ProbComp Bool).run []

/-- The cached sampler that accepts every request word and draws a fresh reply with `sampleBit`. -/
@[expose] noncomputable def cachedBitOracle (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  cachedSamplerOracle (fun _ => true) sampleBit request.2

-- Under the cached sampler, the two answers always agree.
example (x : List Bool) : Pr{let b ← wordRun cachedBitOracle x}[b = false] = 0 := by
  have hlaw := (evalDistEq_runState_cachedSamplerOracle bitCodec (fun _ => 1) readBit
    (fun _ => true) (fun _ => rfl) sampleBit
    (fun _ => by
      rw [sampleBit, Functor.map_map]
      change (id <$> ($ᵗ Bool : ProbComp Bool)) =ᵈ _
      rw [id_map])
    (askTwice x)).map Prod.fst
  rw [Functor.map_map] at hlaw
  refine (hlaw.prEvent_eq fun b => b = false).trans ?_
  rw [prEvent_eq_zero_iff]
  simp [askTwice]

-- A word oracle that samples a fresh reply for every request answers the two queries apart.
example (x : List Bool) :
    Pr{let b ← wordRun (fun _ => StateT.lift sampleBit) x}[b = false] ≠ 0 := by
  rw [ne_eq, prEvent_eq_zero_iff, wordRun, runState_mapLens_ofCodec]
  simp [askTwice, wordOracleImpl, sampleBit, readBit]

end VCVioFrontierTest.RandomOracle
