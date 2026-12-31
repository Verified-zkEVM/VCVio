/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.MerkleCollision
public import HashSigTest.GXMSS.MerkleWitnesses
import all HashSig.GXMSS.Security.Interval.Reductions.MerkleGames

/-!
# Registering the tree with fillers

At the interval of epochs three and four of eight, the tree with fillers hashes seven nodes. The
hash depends on its input and on the order of the two children, so the tests pin the hash inputs
in order, the root, the challenge history after registration, and refusal when the cap is too
small.
-/

public section
namespace GXMSS.MerkleRegistrationProbe
open GXMSS.IntervalMerkle GXMSS.Interval.Unforgeability GXMSS.Reductions
open GXMSS.MerkleWitnessProbe OracleComp OracleSpec TweakableHash

/-- Epochs three and four of eight. -/
@[expose] def middle : NonemptyInterval (Fin (2 ^ 3)) := ⟨(3, 4), by decide⟩

/-- A distinct endpoint for each epoch. -/
@[expose] def ends (e : Fin 8) (_ : Fin 1) : ℕ := e.val + 1

/-- A distinct filler for each frontier node. -/
@[expose] def fillers : Fillers middle ℕ := fun node =>
  500 + 1000 * node.val.1.val + 10 * node.val.2.val

/-- The seven hash inputs of the tree with fillers, computed by hand, in the order of the program's
queries. -/
@[expose] def expectedTargets : List (Tweak × Input) :=
  [(.inr (0, 3), .inr (.inr (fun _ => 4))),
   (.inr (1, 1), .inr (.inl (520, 2))),
   (.inr (2, 0), .inr (.inl (1500, 371))),
   (.inr (0, 4), .inr (.inr (fun _ => 5))),
   (.inr (1, 2), .inr (.inl (2, 550))),
   (.inr (2, 1), .inr (.inl (2853, 1530))),
   (.inr (3, 0), .inr (.inl (2800, 9277)))]

/-- The hash inputs of the tree with fillers: no input below a frontier node, and the children
of a node before the node, left before right. -/
private theorem exact_postorder :
    prunedTargets (witnessInstance 3 1) middle () ends fillers = expectedTargets := by
  simp +decide [prunedTargets, prunedTargetsAt, prunedRootProgram, runLog_bind]

/-- The root of the tree with fillers, computed by hand. -/
theorem exact_root : GXMSS.IntervalMerkle.root (witnessInstance 3 1) middle () ends fillers =
    48080 := by rfl

/-- The program of the tree with fillers over the whole tree. -/
private def treeProgram : OracleComp ((Tweak × Input) →ₒ ℕ) ℕ :=
  prunedRootProgram (witnessInstance 3 1) middle ends fillers 3 0 le_rfl (by decide)

/-- Against the hash itself the program computes the root. -/
private theorem treeProgram_eval :
    evalWithAnswerFn ((witnessInstance 3 1).thf.evalImpl ()) treeProgram = 48080 := by
  rw [treeProgram, evalWithAnswerFn_prunedRootProgram, prunedRoot_eq_subtreeRoot]
  exact exact_root

/-- At a cap of seven the challenge oracle accepts all seven inputs. -/
private theorem registration_at_cap :
    (simulateQ (SM_DT_TCR_oracles
      (SM_DT_TCR_Problem.standalone (witnessInstance 3 1).thf 7) ())
      (SM_DT_TCR_registerProgram _ treeProgram)).run ([], []) =
        pure (some 48080, expectedTargets, []) := by
  rw [SM_DT_TCR_registerProgram_run_of_fresh
    (prob := SM_DT_TCR_Problem.standalone (witnessInstance 3 1).thf 7) (pk := ()) treeProgram
    (show _ = expectedTargets from exact_postorder) (by decide)
    (by simp [TweakFresh, TweakReserved]) (by decide)]
  exact congrArg (fun r => pure (some r, expectedTargets, [])) treeProgram_eval

/-- At a cap of zero the first query is refused and nothing is recorded. -/
private theorem zero_capacity_refuses :
    (simulateQ (SM_DT_TCR_oracles
      (SM_DT_TCR_Problem.standalone (witnessInstance 3 1).thf 0) ())
      (SM_DT_TCR_registerProgram _ treeProgram)).run ([], []) = pure (none, [], []) := by rfl

/-- At a cap of six the root query is refused, after the six inputs before it are recorded. -/
private theorem final_query_refused :
    (simulateQ (SM_DT_TCR_oracles
      (SM_DT_TCR_Problem.standalone (witnessInstance 3 1).thf 6) ())
      (SM_DT_TCR_registerProgram _ treeProgram)).run ([], []) =
        pure (none, expectedTargets.take 6, []) := by rfl

/-- Chain starts whose single chain step gives `ends`. -/
@[expose] def starts (e : Fin 8) (_ : Fin 1) : ℕ := 2 * e.val

/-- The chain step of each of the eight epochs, then the seven hash inputs of the tree. -/
@[expose] def expectedAll : List (Tweak × Input) :=
  [(.inl (0, 0, 0), .inl 0), (.inl (1, 0, 0), .inl 2),
   (.inl (2, 0, 0), .inl 4), (.inl (3, 0, 0), .inl 6),
   (.inl (4, 0, 0), .inl 8), (.inl (5, 0, 0), .inl 10),
   (.inl (6, 0, 0), .inl 12), (.inl (7, 0, 0), .inl 14)] ++ expectedTargets

/-- The chains from `starts` end at `ends`. -/
private theorem endpoints_eq : GXMSS.endpoints (witnessInstance 3 1) () starts = ends := by
  funext e i
  change (witnessInstance 3 1).chain () e i 0 (0 + 1) (starts e i) = ends e i
  rw [HashInstance.chain_succ _ _ _ _ _ _ _ (by decide), HashInstance.chain_zero]
  change (2 * e.val) / 2 + 0 + 1 = e.val + 1
  omega

/-- The chain steps of every epoch, inactive ones included, come before the inputs of the tree
with fillers. -/
private theorem all_targets :
    (runLog ((witnessInstance 3 1).thf.evalImpl ())
      (keyProgram (witnessInstance 3 1) middle starts fillers)).map (·.1) = expectedAll := by
  have hzero (ep : Fin 8) (i : Fin 1) (j : Fin 1) :
      (witnessInstance 3 1).chain () ep i 0 j.val (starts ep i) = starts ep i := by
    have hj : j.val = 0 := by omega
    rw [hj, HashInstance.chain_zero]
  rw [runLog_keyProgram, endpoints_eq, exact_postorder]
  simp only [endpointTargets, chainTargets, hzero, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- At a cap of fifteen, reached exactly, the key material is registered whole. -/
private theorem full_registration :
    (simulateQ (SM_DT_TCR_oracles
      (SM_DT_TCR_Problem.standalone (witnessInstance 3 1).thf 15) ())
      (SM_DT_TCR_registerProgram _ (keyProgram (witnessInstance 3 1) middle starts fillers))).run
        ([], []) = pure (some (ends, 48080), expectedAll, []) := by
  rw [SM_DT_TCR_registerProgram_run_of_fresh _ all_targets (by decide)
    (by simp [TweakFresh, TweakReserved]) (by decide)]
  have hkey := evalWithAnswerFn_keyProgram (witnessInstance 3 1) middle () starts fillers
  rw [endpoints_eq, exact_root] at hkey
  exact congrArg (fun r => pure (some r, expectedAll, [])) hkey

end GXMSS.MerkleRegistrationProbe
