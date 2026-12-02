/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.VerifierClaims
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.PathEntry
public import HashSig.SLHDSA.SHAKE128s.Proof.Extraction.Fors

/-!
# FORS calls in fixed-table verification

The replayed verifier authenticates the selected secret in each FORS tree and
then hashes the recovered roots. These lemmas identify the actual leaf,
authentication-path, and root-compression reads in the verifier trace.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.VerifierProbes

open CacheReplay Extraction CanonicalGraph

/-- The scheme's per-tree payload is the extraction's ordered pair of bytes. -/
theorem fors_pathInput (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address)
    (i : Fin forsTrees) (value : Digest) (step : Fin forsHeight) :
    Hashing.tweakableInput publicSeed
        (SLHDSA.SHAKE128s.Fors.nodeAddress address (step.val + 1)
          (Extraction.Fors.leafIndex indices i / 2 ^ (step.val + 1)))
        (if (indices i).val / 2 ^ step.val % 2 = 0 then
            bytesBE n value ++ bytesBE n ((signature i).authentication step)
          else bytesBE n ((signature i).authentication step) ++ bytesBE n value) =
      PathEntry.pathInput publicSeed (SLHDSA.SHAKE128s.Fors.nodeAddress address)
        (Extraction.Fors.leafIndex indices i) (Extraction.Fors.siblings signature i) value
        step := by
  have hparity : Extraction.Fors.leafIndex indices i / 2 ^ step.val % 2 =
      (indices i).val / 2 ^ step.val % 2 := by
    have heven := Correctness.offset_even i.val forsHeight step.val step.isLt
    rw [Extraction.Fors.leafIndex,
      Correctness.offset_div_pow _ _ _ _ (Nat.le_of_lt step.isLt)]
    simp [Nat.add_mod, heven]
  simp only [PathEntry.pathInput, BinaryPath.pairBytes, BinaryPath.ordered, hparity,
    Extraction.Fors.siblings, dite_eq_left step.isLt, Fin.eta]
  split <;> rfl

/-- One FORS tree's root recovery: compress the revealed secret, then climb the authentication
path, with the path written in the form `PathEntry` names. -/
@[expose] def forsTreeRoot (signature : ForsSignature) (indices : SLHDSA.SHAKE128s.Fors.Indices)
    (publicSeed : Digest) (address : Address) (i : Fin forsTrees) : OracleComp HashSpec Digest :=
  (Hashing.shortHash (m := OracleComp HashSpec)
      (Hashing.tweakableInput publicSeed
        (SLHDSA.SHAKE128s.Fors.nodeAddress address 0 (Extraction.Fors.leafIndex indices i))
        (bytesBE n (signature i).secret))) >>= fun leaf =>
    (List.finRange forsHeight).foldlM (m := OracleComp HashSpec)
      (fun value step => Hashing.shortHash
        (PathEntry.pathInput publicSeed (SLHDSA.SHAKE128s.Fors.nodeAddress address)
          (Extraction.Fors.leafIndex indices i) (Extraction.Fors.siblings signature i) value step))
      leaf

/-- Algorithm 17 is the fourteen tree recoveries, then one compression. -/
theorem fors_eq_trees_bind_compression (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address) :
    (SLHDSA.SHAKE128s.Fors.publicKeyFromSignature (m := OracleComp HashSpec) signature indices
        publicSeed address) =
      sequenceFin forsTrees (forsTreeRoot signature indices publicSeed address) >>= fun roots =>
        Hashing.shortHash (m := OracleComp HashSpec)
          (Hashing.tweakableInput publicSeed (Extraction.Fors.rootAddress address)
            (digestArrayBytes roots)) := by
  rw [Fors.publicKeyFromSignature_eq_fold]
  refine congrArg (fun trees : OracleComp HashSpec (Fin forsTrees → Digest) =>
    trees >>= fun roots => Hashing.shortHash (m := OracleComp HashSpec)
      (Hashing.tweakableInput publicSeed (Extraction.Fors.rootAddress address)
        (digestArrayBytes roots))) ?_
  refine congrArg (sequenceFin forsTrees) (funext fun i => ?_)
  refine congrArg (Bind.bind _) (funext fun leaf => ?_)
  refine congrArg (fun body => (List.finRange forsHeight).foldlM
    (m := OracleComp HashSpec) body leaf) (funext fun value => funext fun step => ?_)
  rw [← fors_pathInput signature indices publicSeed address i value step]
  rfl

/-- The replayed tree recovery is the extraction's recovered root. -/
theorem simulateQ_forsTreeRoot (cache : QueryCache HashSpec) (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address)
    (i : Fin forsTrees) :
    (simulateQ (CacheReplay.replay cache)
        (forsTreeRoot signature indices publicSeed address i) : Id Digest) =
      Extraction.Fors.recoveredRoot (CacheReplay.replayQuery cache) signature indices publicSeed
        address i := by
  rw [forsTreeRoot]
  simp only [simulateQ_bind, VerifierNaturality.foldlM_simulate (CacheReplay.replay cache),
    Correctness.foldlM_id]
  simp only [Extraction.Fors.recoveredRoot]
  refine congrArg (fun body => (List.finRange forsHeight).foldl body
    (Extraction.Fors.recoveredLeaf (CacheReplay.replayQuery cache) signature indices publicSeed
      address i)) (funext fun value => funext fun step => ?_)
  rw [← fors_pathInput signature indices publicSeed address i value step]
  rfl

/-- The replayed recovery of all fourteen trees. -/
theorem simulateQ_forsTrees (cache : QueryCache HashSpec) (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address) :
    (simulateQ (CacheReplay.replay cache)
        (sequenceFin forsTrees (forsTreeRoot signature indices publicSeed address)) :
          Id (Fin forsTrees → Digest)) =
      Extraction.Fors.recoveredRoot (CacheReplay.replayQuery cache) signature indices publicSeed
        address := by
  rw [VerifierNaturality.sequenceFin_simulate (CacheReplay.replay cache),
    Correctness.sequenceFin_id]
  funext i
  exact simulateQ_forsTreeRoot cache signature indices publicSeed address i

/-! ## The three FORS sites -/

/-- Descend into the recovery of one FORS tree. -/
theorem queriesUnder_fors_tree (cache : QueryCache HashSpec) (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address)
    (i : Fin forsTrees) (probe : Bytes)
    (hquery : QueriesUnder cache (forsTreeRoot signature indices publicSeed address i) probe) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Fors.publicKeyFromSignature (m := OracleComp HashSpec) signature indices
        publicSeed address) probe := by
  rw [fors_eq_trees_bind_compression]
  exact queriesUnder_bind cache _ _ probe
    (queriesUnder_sequenceFin cache forsTrees _ i probe hquery)

/-- **The root compression consults the recovered roots' bytes.** -/
theorem queriesUnder_fors_compression (cache : QueryCache HashSpec) (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Fors.publicKeyFromSignature (m := OracleComp HashSpec) signature indices
        publicSeed address)
      (Hashing.tweakableInput publicSeed (Extraction.Fors.rootAddress address)
        (digestArrayBytes (Extraction.Fors.recoveredRoot (CacheReplay.replayQuery cache)
          signature indices publicSeed address))) := by
  rw [fors_eq_trees_bind_compression, ← simulateQ_forsTrees]
  exact queriesUnder_compression cache _ publicSeed _ digestArrayBytes

/-- **Each step of each tree's authentication path consults its input**, at the running value
the extraction's `BinaryPath.value` names. -/
theorem queriesUnder_fors_path (cache : QueryCache HashSpec) (signature : ForsSignature)
    (indices : SLHDSA.SHAKE128s.Fors.Indices) (publicSeed : Digest) (address : Address)
    (i : Fin forsTrees) (step : Fin forsHeight) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Fors.publicKeyFromSignature (m := OracleComp HashSpec) signature indices
        publicSeed address)
      (PathEntry.pathInput publicSeed (SLHDSA.SHAKE128s.Fors.nodeAddress address)
        (Extraction.Fors.leafIndex indices i) (Extraction.Fors.siblings signature i)
        (BinaryPath.value
          (PathEntry.pathCombine cache publicSeed (SLHDSA.SHAKE128s.Fors.nodeAddress address))
          (Extraction.Fors.leafIndex indices i)
          (Extraction.Fors.recoveredLeaf (CacheReplay.replayQuery cache) signature indices
            publicSeed address i)
          (Extraction.Fors.siblings signature i) step.val) step) := by
  refine queriesUnder_fors_tree cache signature indices publicSeed address i _ ?_
  rw [forsTreeRoot]
  refine queriesUnder_bind_right cache _ _ _ ?_
  rw [show (simulateQ (CacheReplay.replay cache) (Hashing.shortHash (m := OracleComp HashSpec)
      (Hashing.tweakableInput publicSeed
        (SLHDSA.SHAKE128s.Fors.nodeAddress address 0 (Extraction.Fors.leafIndex indices i))
        (bytesBE n (signature i).secret))) : Id Digest) =
      Extraction.Fors.recoveredLeaf (CacheReplay.replayQuery cache) signature indices publicSeed
        address i from rfl]
  exact PathEntry.queriesUnder_pathInput cache publicSeed _ _ _ _ step

end SLHDSA.SHAKE128s.VerifierProbes
