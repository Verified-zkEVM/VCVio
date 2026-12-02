/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Sampling
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Transport
import HashSig.SLHDSA.SHAKE128s.Proof.WarmedSplit
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.SameRandomizer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.HiddenVerifier

/-!
# Key generation and verification at the canonical table

The FIPS key-generation law retains the raw table together with the generated keys.
The final verifier reads the same table that answered the adversary and signer.
-/

public section

open OracleComp OracleSpec Quantum

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph QuantumGame

/-- Stock wire queries at a fixed raw table, with uniform coins forwarded. -/
abbrev wireReads (H : Bytes → HashOutput) :=
  unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ H))

private theorem fixedHash (H : Bytes → HashOutput) {α : Type} (p : OracleComp HashSpec α) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) (liftM p : OracleComp OracleWorld α) =
      pure (simulateQ (QueryImpl.ofFn H) p : Id α) := by
  exact (QueryImpl.simulateQ_add_liftM_right (spec₁' := unifSpec) (spec₂' := HashSpec)
    (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
    ((QueryImpl.ofFn H).liftTarget ProbComp) p).trans (simulateQ_liftTarget ..)

private theorem simulate_relabel (H : Bytes → HashOutput) {α : Type}
    (p : OracleComp OracleWorld α) :
    simulateQ (wireReads H) (simulateQ (Bridge.relabel Bridge.answerEquiv) p) =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | x)
  · rfl
  · simp only [Bridge.relabel, unifFwdAnswerImpl]
    change Bridge.answerEquiv.symm <$> (pure (Bridge.answerEquiv (H x)) : ProbComp _) = _
    rw [map_pure, Equiv.symm_apply_apply]
    rfl

/-- Stock wire keys computed from a raw table and the three paper seeds. -/
abbrev mappedKeys (H : Bytes → HashOutput) (t : Digest × Digest × Digest) :=
  Prod.map Bridge.skMap Bridge.pkMap
    (@Scheme.keygenInternal Id Id.instMonad (⟨H⟩ : HasQuery HashSpec Id) t.1 t.2.1 t.2.2)

/-- At a fixed table, stock key generation samples the three independent seeds and evaluates
the honest root on that table. The returned keys are in the stock FIPS representation. -/
theorem wireKeygen_fixed (H : Bytes → HashOutput) :
    simulateQ (wireReads H) FIPS205.scheme.keygen =ᵈ mappedKeys H <$> Bridge.paperSeeds := by
  rw [Bridge.scheme_keygen, simulateQ_bind]
  have coins : simulateQ (wireReads H)
      (liftM Bridge.fipsSeeds : OracleComp (Game.World FIPS205.Answer) _) = Bridge.fipsSeeds := by
    simp [wireReads, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left]
  rw [coins]
  refine (Bridge.map_seedMap_paperSeeds.symm.bind_left _).trans ?_
  rw [bind_map_left, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun t => ?_
  rw [← Bridge.keygenInternal_eq, simulateQ_map, simulate_relabel,
    WarmedSplit.keygenInternal_liftM, fixedHash]
  change Prod.map Bridge.skMap Bridge.pkMap <$>
    (pure (simulateQ (QueryImpl.ofFn H) _) : ProbComp _) =ᵈ _
  rw [map_pure, @Correctness.Naturality.keygenInternal_simulate Id Id.instMonad _
    (QueryImpl.ofFn H) (⟨H⟩ : HasQuery HashSpec Id) (fun _ => rfl)]
  rfl

/-- Running the ordinary verifier with its uniform-coin port enabled gives the deterministic
decision used by the canonical terminal event, for every request and signature byte string. -/
theorem wireVerify_fixed (H : Bytes → HashOutput) (pk : PublicKey) (g : Game.Forgery) :
    simulateQ (wireReads H) (FIPS205.scheme.verify (Bridge.pkMap pk) g.message g.signature) =
      pure (HiddenVerifier.wireVerifyResult (QueryCache.ofFn (some ∘ H))
        pk g.message g.signature) := by
  rw [← Bridge.simulateQ_relabel_verify, simulate_relabel, WarmedSplit.verify_liftM,
    fixedHash]
  change pure (simulateQ (QueryImpl.ofFn H) _) = _
  rw [@VerifierNaturality.verify_simulate Id Id.instMonad _
    (QueryImpl.ofFn H) (⟨H⟩ : HasQuery HashSpec Id) (fun _ => rfl)]
  unfold HiddenVerifier.wireVerifyResult
  rw [SameRandomizer.fixed_verify]
  have h : SameRandomizer.paperTable (HiddenVerifier.replayWire (QueryCache.ofFn (some ∘ H))) =
      QueryImpl.ofFn H := by
    ext x : 1
    simp [SameRandomizer.paperTable, HiddenVerifier.replayWire, CacheReplay.replay, QueryImpl.ofFn]
  rw [h]
  rfl

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- The canonical setup's key pair in stock wire representation. -/
abbrev canonicalKeys (setup : Setup) := (Bridge.skMap setup.sk, Bridge.pkMap setup.pk)

private theorem mappedKeys_full (setup : Setup) (base : Bytes → HashOutput) :
    mappedKeys (full setup base) (setup.secretSeed, setup.prf, setup.publicSeed) =
      canonicalKeys setup := by
  unfold mappedKeys
  rw [keygenInternal_full]
  rfl

/-- With the public and PRF seeds fixed, the overlaid table and canonical wire keys have
the law of a uniform table and the keys computed from an independent secret seed. -/
theorem uniformSample_full_with_keys (D : Finset Bytes) (publicSeed prf : Digest)
    (hD : ∀ cells node, canonicalInput publicSeed cells node ∈ D) :
    ((fun p : (D → HashOutput) × (Cells × Padding) =>
      let setup : Setup := ⟨prf, publicSeed, p.2⟩
      ((fun x : D => full setup (extendHashTable D p.1) x), canonicalKeys setup)) <$>
        ($ᵗ ((D → HashOutput) × (Cells × Padding)) : ProbComp _)) =ᵈ
      ((fun p : (D → HashOutput) × Digest =>
        (p.1, mappedKeys (extendHashTable D p.1) (p.2, prf, publicSeed))) <$>
          ($ᵗ ((D → HashOutput) × Digest) : ProbComp _)) := by
  let keys := fun p : (D → HashOutput) × Digest =>
    (p.1, mappedKeys (extendHashTable D p.1) (p.2, prf, publicSeed))
  have law := (uniformSample_full_with_seed D publicSeed hD prf).map keys
  rw [Functor.map_map] at law
  have hkeys (p : (D → HashOutput) × (Cells × Padding)) :
      let setup : Setup := ⟨prf, publicSeed, p.2⟩
      mappedKeys (extendHashTable D (fun x : D => full setup (extendHashTable D p.1) x))
        (setup.secretSeed, prf, publicSeed) = canonicalKeys setup := by
    dsimp only
    rw [extendTable_full D (⟨prf, publicSeed, p.2⟩ : Setup) p.1 (hD p.2.1)]
    exact mappedKeys_full ⟨prf, publicSeed, p.2⟩ (extendHashTable D p.1)
  simp only [Setup.secretSeed] at hkeys
  simpa only [keys, hkeys] using law

/-- The canonical sampler and stock FIPS key generation give the same joint law of
the finite raw table and both wire keys, including setups outside the good event. -/
theorem canonicalTable_keygen_eq_stock (D : Finset Bytes) (hD : canonicalDomain ⊆ D) :
    (do
      let seeds ← $ᵗ (Digest × Digest)
      let p ← $ᵗ ((D → HashOutput) × (Cells × Padding))
      let setup : Setup := ⟨seeds.1, seeds.2, p.2⟩
      return ((fun x : D => full setup (extendHashTable D p.1) x), canonicalKeys setup)
      : ProbComp _) =ᵈ (do
      let table ← $ᵗ (D → HashOutput)
      let keys ← simulateQ (wireReads (extendHashTable D table)) FIPS205.scheme.keygen
      return (table, keys) : ProbComp _) := by
  let result := fun (s : Digest × Digest) (p : (D → HashOutput) × Digest) =>
    (p.1, mappedKeys (extendHashTable D p.1) (p.2, s))
  refine EvalDistEq.trans (my := ($ᵗ (Digest × Digest) : ProbComp _) >>= fun seeds =>
    result seeds <$> ($ᵗ ((D → HashOutput) × Digest) : ProbComp _)) (EvalDistEq.bind_right
    ($ᵗ (Digest × Digest) : ProbComp _) (fun seeds => ?_)) ?_
  · simpa only [map_eq_bind_pure_comp, Function.comp_def, result] using
      (uniformSample_full_with_keys D seeds.2 seeds.1
      (fun cells node => hD (canonicalInput_mem_canonicalDomain _ cells node)))
  · simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    rw [SampleableType.uniformSample_prod_eq_bind (D → HashOutput) Digest]
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun table => ?_
    refine EvalDistEq.trans ?_ ((wireKeygen_fixed (extendHashTable D table)).bind_left _).symm
    rw [bind_map_left, Bridge.paperSeeds]
    simp only [bind_assoc, pure_bind, SampleableType.uniformSample_prod_eq_bind Digest Digest]
    rfl

/-- With the table-derived signing memo, erasing the disclosure ledger and applying the
terminal decision yields the stock adversary followed by stock verification. Each surviving
branch retains its forgery, ordered log, verification bit and unnormalized workspace. -/
theorem fullTerminal_verified_eq_fixedStock {B : ℕ} {E : QReg} (setup : Setup)
    (base : Bytes → HashOutput) (adv : Adversary B E (PublicKeyCore FIPS205.core)) :
    let H := full setup base
    let memo := fun frame => Hashing.truncate
      (H (Hashing.randomizerInput setup.prf setup.publicSeed frame))
    let R := fullWireRuntime (B := B) H (signingResult memo setup H)
    let p := adv.main (Bridge.pkMap setup.pk)
    let terminal := fullTerminal QuantumGame.Address.bytes base memo setup .instruments
      (wireProgram p []) []
    let leaves := QuantumComp₂.leafEquiv (QReg.of (Workspace B E))
      (Game.Forgery × Game.SigningLog)
    let erased : SubInstrument (Workspace B E × Unit) (Workspace B E × Unit)
        (Game.Forgery × Game.SigningLog) :=
      (terminal.bind (fun b => DSubInstrument.ret (fun z => z.1 × Unit) b.2)).comap
        leaves leaves.injective
    SubInstrument.bind erased (fun z => SubInstrument.pure (z, HiddenVerifier.wireVerifyResult
      (QueryCache.ofFn (some ∘ H)) setup.pk z.1.message z.1.signature)) =
      R.run₂ .instruments (do
        let z ← fixedWireAdversary FIPS205.scheme (Bridge.skMap setup.sk) H p []
        let verified ← (simulateQ (wireReads H)
          (FIPS205.scheme.verify (Bridge.pkMap setup.pk) z.1.message z.1.signature)).toQuantumAt
            (QComp.coinImpl _ (QReg.of (Workspace B E)))
        return (z, verified)) := by
  dsimp only
  rw [fullTerminal_wireProgram_eq_fixedStock setup base _ (fun _ => rfl)]
  simp only [bind, QuantumRuntime.run₂_bind]
  apply congrArg
  funext z
  rw [wireVerify_fixed _ _ z.1, toQuantumAt_pure, QuantumRuntime.run₂_pure,
    SubInstrument.pure_bind]
  let H := full setup base
  let memo := fun frame => Hashing.truncate
    (H (Hashing.randomizerInput setup.prf setup.publicSeed frame))
  let R := fullWireRuntime (B := B) H (signingResult memo setup H)
  exact (QuantumRuntime.run₂_pure (A := QReg.of (Workspace B E)) R .instruments _).symm

end SLHDSA.SHAKE128s.CanonicalOverlay
