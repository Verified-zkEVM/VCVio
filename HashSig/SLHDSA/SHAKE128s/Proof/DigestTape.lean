/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module

import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
import VCVio.OracleComp.Constructions.Replicate
public import HashSig.SLHDSA.SHAKE128s.Proof.GrowthCharge
public import HashSig.SLHDSA.SHAKE128s.Proof.ForsAdaptiveTargets
public import HashSig.SLHDSA.SHAKE128s.Proof.ForsDisclosureTape
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import HashSig.SLHDSA.SHAKE128s.Proof.KeygenUniform
public import HashSig.SLHDSA.SHAKE128s.Proof.MessageDigest

/-!
# The adaptively recorded digest tape

The signing oracle's `H_msg` inputs depend on the messages the adversary chooses and on the
randomizers it never sees, so the coordinates of a digest tape are selected adaptively during a
run. This file supplies the instrumented random oracle for that.

`recorder keep` is the shared random oracle that records, in query order, the input and answer
of every query that both misses the cache and whose input passes a test `keep` (in the
experiment, "the input is in `H_msg` format"). The recording is a write-only component of the
state: it never influences an answer, so `mem_support_rom` carries every recorded run to a run
of the plain oracle `KeygenUniform.rom`, and an installed answer persists verbatim along a
recorded run (`recorder_cache_value_persists`). The inputs are recorded alongside the answers
because the coverage charge needs two tape coordinates to be *distinct*.

`padding` draws independent uniform values to pad a short recording out to a full tape, and
`viewTape_uniform` says a uniform word of answers has a uniform tape of parsed views.
-/

public section

open OracleComp OracleSpec ENNReal

namespace SLHDSA.SHAKE128s.DigestTape

/-! ## The recording oracle -/

/-- A recording: the inputs queried and the answers they drew, in query order. The input is
carried because the leave-one-out charge needs two coordinates of the tape to be *distinct*,
and distinct inputs are what the game supplies. -/
abbrev Record := List (Bytes × HashOutput)

/-- The cache together with the recording so far. -/
abbrev RecordState := QueryCache HashSpec × Record

open scoped Classical in
/-- The shared random oracle, recording the answer of every *fresh* query whose input passes
`keep`. A cache hit records nothing: it draws no randomness, so it contributes no tape
coordinate. -/
@[expose] noncomputable def recorder (keep : Bytes → Prop) :
    QueryImpl OracleWorld (StateT RecordState ProbComp) where
  toFun queried state :=
    match queried with
      | Sum.inl coin => do
          let value ← ($ᵗ (OracleWorld.Range (Sum.inl coin)) : ProbComp _)
          pure (value, state)
      | Sum.inr input => do
          let step ← (randomOracle input).run state.1
          pure (step.1, (step.2,
            if keep input ∧ state.1 input = none then state.2 ++ [(input, step.1)]
            else state.2))

open scoped Classical in
/-- On a private uniform sample the recording oracle draws and leaves the state alone. -/
theorem recorder_run_inl (keep : Bytes → Prop) (coin : unifSpec.Domain) (state : RecordState) :
    ((recorder keep) (Sum.inl coin)).run state =
      ($ᵗ (OracleWorld.Range (Sum.inl coin)) : ProbComp _) >>= fun value =>
        (pure (value, state) : ProbComp _) := rfl

open scoped Classical in
/-- On a hash query the recording oracle is the shared oracle followed by the append. -/
theorem recorder_run_inr (keep : Bytes → Prop) (input : Bytes) (state : RecordState) :
    ((recorder keep) (Sum.inr input)).run state =
      (randomOracle input).run state.1 >>= fun step =>
        (pure (step.1, (step.2,
          if keep input ∧ state.1 input = none then state.2 ++ [(input, step.1)]
          else state.2)) :
          ProbComp _) := rfl

/-- The shared oracle on a private uniform sample. -/
theorem rom_run_inl (coin : unifSpec.Domain) (cache : QueryCache HashSpec) :
    (KeygenUniform.rom (Sum.inl coin)).run cache =
      ($ᵗ (OracleWorld.Range (Sum.inl coin)) : ProbComp _) >>= fun value =>
        (pure (value, cache) : ProbComp _) := rfl

/-- The shared oracle on a hash query is the lazily sampled cache. -/
theorem rom_run_inr (input : Bytes) (cache : QueryCache HashSpec) :
    (KeygenUniform.rom (Sum.inr input)).run cache = (randomOracle input).run cache := rfl

/-- A block of `trials` independent uniform answers, used to pad a short recording out to a
full tape. -/
@[expose] noncomputable def padding (n : Nat) : ProbComp (List HashOutput) :=
  replicate n ($ᵗ HashOutput : ProbComp HashOutput)

/-- Every recorded run is a run: dropping the recording lands in the support of the plain run
of the shared oracle. This lets a fact proved about the game, such as a budget or a cache
shape, be used under the instrumentation. -/
theorem mem_support_rom {α : Type} (keep : Bytes → Prop)
    (computation : OracleComp OracleWorld α) (state : RecordState) (result : α × RecordState)
    (hmem : result ∈ support ((simulateQ (recorder keep) computation).run state)) :
    (result.1, result.2.1) ∈ support ((simulateQ KeygenUniform.rom computation).run state.1) := by
  refine mem_support_run_simulateQ_of_query_map_eq (recorder keep) KeygenUniform.rom
    Prod.fst ?_ computation state hmem
  rintro (coin | input) s
  · rw [recorder_run_inl, rom_run_inl, map_bind]
    simp only [map_pure, Prod.map_apply, id_eq]
  · rw [recorder_run_inr, rom_run_inr, map_bind]
    simp only [map_pure, Prod.map_apply, id_eq, Prod.mk.eta, bind_pure]

/-! ## Persistence of installed answers -/

/-- An installed answer persists verbatim along a recorded run. -/
theorem recorder_cache_value_persists {α : Type} (keep : Bytes → Prop)
    (computation : OracleComp OracleWorld α) (state : RecordState) (result : α × RecordState)
    (hmem : result ∈ support ((simulateQ (recorder keep) computation).run state))
    (input : Bytes) (answer : HashOutput) (hentry : state.1 input = some answer) :
    result.2.1 input = some answer := by
  have hle : state.1 ≤ result.2.1 :=
    le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl computation
      (z := (result.1, result.2.1)) (mem_support_rom keep computation state result hmem)
  exact QueryCache.le_def.mp hle hentry

/-! ## The padding and the view tape -/

/-- Padding draws the same independent samples as the generic list replication program. -/
theorem padding_eq_replicate (n : Nat) :
    padding n = replicate n ($ᵗ HashOutput : ProbComp HashOutput) := by
  rfl

/-- An empty block consumes no randomness. -/
theorem padding_zero : padding 0 = pure [] := replicate_zero _

/-- The first answer of a nonempty block is independent of the rest. -/
theorem padding_succ (n : ℕ) :
    padding (n + 1) = (do
      let value ← ($ᵗ HashOutput : ProbComp HashOutput)
      let rest ← padding n
      pure (value :: rest)) := replicate_succ_bind _ _

/-- Uniform padding has full support on the lists of the requested length. -/
theorem mem_support_padding_iff (n : Nat) (tape : List HashOutput) :
    tape ∈ support (padding n) ↔ tape.length = n := by
  rw [padding_eq_replicate, support_replicate]
  exact and_iff_left fun _ _ => mem_support_uniformSample (α := HashOutput)

/-- The padding block has exactly the length it was asked for. -/
theorem padding_length (trials : Nat) (pad : List HashOutput)
    (hmem : pad ∈ support (padding trials)) : pad.length = trials :=
  (mem_support_padding_iff trials pad).1 hmem

/-- Coordinatewise, a uniform word of answers has a uniform tape of parsed views. -/
theorem viewTape_uniform (trials : Nat) :
    ((fun word index => MessageDigest.parse (word index)) <$>
        ($ᵗ (Fin trials → HashOutput) : ProbComp (Fin trials → HashOutput))) =ᵈ
      ($ᵗ (ForsDisclosureTape.Tape trials) :
        ProbComp (ForsDisclosureTape.Tape trials)) := by
  classical
  let coordinate : HashOutput ≃ MessageDigest.View × (BitVec 2 × BitVec 7) :=
    Equiv.ofBijective MessageDigest.split MessageDigest.split_bijective
  let regroup : (Fin trials → HashOutput) ≃
      ForsDisclosureTape.Tape trials × (Fin trials → BitVec 2 × BitVec 7) :=
    (Equiv.piCongrRight (fun _ => coordinate)).trans
      (Equiv.arrowProdEquivProdArrow (Fin trials) (fun _ => MessageDigest.View)
        (fun _ => BitVec 2 × BitVec 7))
  have hmap : (fun word : Fin trials → HashOutput =>
        fun index => MessageDigest.parse (word index)) <$>
        ($ᵗ (Fin trials → HashOutput) : ProbComp (Fin trials → HashOutput)) =
      Prod.fst <$> (regroup <$> ($ᵗ (Fin trials → HashOutput) :
        ProbComp (Fin trials → HashOutput))) := by
    rw [Functor.map_map]
    rfl
  have hinner : regroup <$> ($ᵗ (Fin trials → HashOutput) :
        ProbComp (Fin trials → HashOutput)) =ᵈ
      ($ᵗ (ForsDisclosureTape.Tape trials × (Fin trials → BitVec 2 × BitVec 7)) :
        ProbComp (ForsDisclosureTape.Tape trials × (Fin trials → BitVec 2 × BitVec 7))) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective regroup.bijective
  rw [hmap]
  refine (hinner.map Prod.fst).trans (EvalDistEq.of_forall_prEvent_eq fun p => ?_)
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_fst p

end SLHDSA.SHAKE128s.DigestTape
