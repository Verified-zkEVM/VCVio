/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import all HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import HashSig.GXMSS.Security.Auxiliary.ChainSelection
import all HashSig.GXMSS.Chain

/-!
# The spliced interaction on a small tree

A constant hash on a tree of height three with one chain of one step per epoch, at the interval
of epochs three and four, spliced at epoch three. The adversary asks for signatures at an inactive
epoch, at an active epoch where encoding succeeds and at one where it fails, each twice, and then
once more at an epoch chosen by the chain value it received. The tests pin the whole interaction
for both answers, and check that the honest answer gives the ordinary interaction.
-/

public section
namespace GXMSS.SplicedViewProbe
open GXMSS.IntervalMerkle GXMSS.Interval.Reductions GXMSS.Reductions
open SyncSignatureAlg IncomparableEncoding OracleComp OracleSpec

/-- Epochs three and four of eight. -/
@[expose] def middle : NonemptyInterval (Fin (2 ^ 3)) := ⟨(3, 4), by decide⟩

/-- A constant hash on tagged inputs, so the spliced answer appears in the signature unchanged. -/
@[expose] def hash : HashInstance Unit ((Fin 8 × Fin 1 × Fin 1) ⊕ (Fin 4 × Fin 8))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin 1 → Bool))) Bool 3 1 1 where
  thf := ⟨pure (), fun _ _ _ => false⟩
  digestInput := ⟨Sum.inl, Sum.inl_injective⟩
  pairInput := ⟨fun pair => Sum.inr (Sum.inl pair),
    Function.Injective.comp Sum.inr_injective Sum.inl_injective⟩
  vectorInput := ⟨fun vector => Sum.inr (Sum.inr vector),
    Function.Injective.comp Sum.inr_injective Sum.inr_injective⟩
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun c t => Sum.inl_ne_inr (a := c) (b := t)

/-- A true message encodes to the word of the greatest digit; a false message fails. -/
@[expose] def enc : IncomparableEncoding Unit Bool Unit (Fin 8) 1 2 where
  code := {fun _ => 1}
  incomparable := by
    intro x hx y hy hne
    exact (hne ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)).elim
  encode := fun _ msg _ _ => if msg then some (fun _ => 1) else none
  mem_code_of_encode_eq_some := by
    intro _ msg _ _ x h
    cases msg <;> simp_all [eq_comm]

/-- Every chain starts at `false`. -/
@[expose] def starts : Fin 8 → Fin 1 → Bool := fun _ _ => false

/-- Every filler is `false`. -/
@[expose] def fillers : Fillers middle Bool := fun _ => false

/-- The step at position zero of the chain of epoch three. -/
@[expose] def guess : Guess 3 1 1 := (3, 0, ⟨0, by decide⟩)

/-- The signature at epoch three, spliced with `response`. -/
def signature (response : Bool) : GXMSS.Signature Unit Bool 3 1 :=
  intervalSplicedSignatureOfWord hash middle () guess response starts
    (splicedEndpoints hash () guess response starts) fillers 3 ((fun _ => 1), ())

private def signingQuery (ep : Fin 8) (msg : Bool) :
    OracleComp (unifSpec + signingSpec (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1))
      (Option (GXMSS.Signature Unit Bool 3 1)) :=
  (unifSpec + signingSpec (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1)).query (.inr (ep, msg))

/-- Requests at epochs two, three and four, each repeated, then a request at epoch one or six,
chosen by the chain value received at epoch three. -/
def adversary : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
    (GXMSS.Signature Unit Bool 3 1) where
  forge _ := do
    let inactive ← signingQuery 2 false
    let inactiveRepeat ← signingQuery 2 true
    let success ← signingQuery 3 true
    let successRepeat ← signingQuery 3 false
    let exhausted ← signingQuery 4 false
    let exhaustedRepeat ← signingQuery 4 true
    let response := (success.map fun sig => sig.ots 0).getD false
    let extra ← signingQuery (if response then 1 else 6) true
    let checks := inactive.isNone && inactiveRepeat.isNone && success.isSome &&
      successRepeat.isNone && exhausted.isNone && exhaustedRepeat.isNone && extra.isNone
    pure (3, checks && response, success.getD (signature false))

/-- The first request at each epoch, with the signature at epoch three. -/
@[expose] def expectedHistory (response : Bool) :
    History (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) :=
  let h₁ := Function.update emptyHistory 2 (some (false, none))
  let h₂ := Function.update h₁ 3 (some (true, some (signature response)))
  let h₃ := Function.update h₂ 4 (some (false, none))
  Function.update h₃ (if response then 1 else 6) (some (true, none))

/-- The public key from the spliced endpoints, the forgery and `expectedHistory`. -/
def expected (response : Bool) :
    ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1) :=
  (⟨root hash middle () (splicedEndpoints hash () guess response starts) fillers, ()⟩,
    (3, response, signature response), expectedHistory response)

/-- Only the first requests at the active epochs three and four sample a randomizer. -/
theorem whole_adaptive_program (response : Bool) :
    chainSpliceView hash enc 1 middle adversary () guess response starts fillers = (do
      let _ ← ($ᵗ Unit : ProbComp Unit)
      let _ ← ($ᵗ Unit : ProbComp Unit)
      pure (expected response)) := by
  cases response <;>
    dsimp only [chainSpliceView, adversary, signingQuery, Forgery, ExperimentResult,
      runWithSigningKernel] <;>
    simp only [run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure] <;>
    dsimp only [StateT.run, StateT.bind, StateT.pure, signingKernelOracle,
      intervalSplicedSign, contextSplicedSign, intervalChainContext] <;>
    simp [IncomparableEncoding.retry_one, IncomparableEncoding.attempt, enc,
      record, emptyHistory, Function.update,
      NonemptyInterval.mem_def, middle, guess, signature, intervalSplicedSignatureOfWord,
      contextSplicedSignatureOfWord, splicedChainValue, Guess.epoch, Guess.chain,
      Guess.position, expected, expectedHistory, map_eq_bind_pure_comp, bind_assoc] <;>
    rfl

/-- With the honest answer, the spliced interaction is the ordinary one, for every adversary. -/
theorem honest_view (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
    (GXMSS.Signature Unit Bool 3 1)) :
    chainSpliceView hash enc 1 middle A () guess false starts fillers =
      GXMSS.Interval.viewFromKeys hash enc 1 middle A () starts fillers :=
  chainSpliceView_honest hash enc 1 middle A () guess starts fillers

private def treeHash : HashInstance Unit ((Fin 8 × Fin 1 × Fin 1) ⊕ (Fin 4 × Fin 8))
    (Bool ⊕ ((Bool × Bool) ⊕ (Fin 1 → Bool))) Bool 3 1 1 :=
  { hash with thf := ⟨pure (), fun _ _ x => match x with
      | .inl d => d
      | .inr (.inl (l, r)) => xor l r
      | .inr (.inr word) => word 0⟩ }

/-- Read the public root and the top sibling in the signature at epoch four. -/
private def pathAdversary : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool)
    (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) where
  forge pk := do
    let sig ← signingQuery 4 true
    pure (4, pk.root, sig.getD ⟨(), fun _ => false, fun _ => false⟩)

/-- Splicing epoch three changes both the public root and epoch four's top sibling. -/
private theorem root_and_returned_path (response : Bool) :
    (fun out => (out.2.1.2.1, out.2.1.2.2.path 2)) <$>
      chainSpliceView treeHash enc 1 middle pathAdversary () guess response starts fillers =
      (do
        let _ ← ($ᵗ Unit : ProbComp Unit)
        pure (response, response)) := by
  cases response <;>
    dsimp only [chainSpliceView, pathAdversary, signingQuery, Forgery, ExperimentResult,
      runWithSigningKernel] <;>
    simp only [map_bind, map_pure, run_simulateQ_query_bind, simulateQ_pure, StateT.run_pure] <;>
    dsimp only [StateT.run, StateT.bind, StateT.pure, signingKernelOracle,
      intervalSplicedSign, contextSplicedSign, intervalChainContext] <;>
    simp [IncomparableEncoding.retry_one, IncomparableEncoding.attempt, enc,
      record, emptyHistory, NonemptyInterval.mem_def, middle,
      map_eq_bind_pure_comp, bind_assoc] <;> rfl

end GXMSS.SplicedViewProbe
