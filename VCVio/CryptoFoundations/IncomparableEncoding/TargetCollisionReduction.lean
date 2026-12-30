/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.IncomparableEncoding.TargetCollisionResistance
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTRTCR
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Encoding target collisions reduce to SM-rTCR

A `Bridge` says that an incomparable encoding computes a tweakable hash of the message and the
randomizer at the epoch's tweak, accepts some hash outputs, and maps each accepted output
injectively to its codeword. For such an encoding, `advantage_le_hash` bounds the target-collision
advantage of any adversary by the SM-rTCR advantage of `reduction` applied to it, with the same
record cap and retry cap.

The reduction runs the source adversary, forwards each challenge query to the SM-rTCR challenge
oracle at the epoch's tweak, and maps each returned hash output to its codeword. At the end it
names the first recorded target that the source collision hits.

The Winternitz encoding (`accepts` always true) and the target-sum encoding (`accepts` tests the
digit sum) are the two bridges in the paper.

## References

- Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum Ethereum*,
  [ePrint 2025/055](https://eprint.iacr.org/2025/055), Lemmas 6 and 8.
-/

public section

namespace IncomparableEncoding.TargetCollisionReduction

open OracleComp OracleSpec TargetCollisionResistance TweakableHash

variable {PP M R E Tweak Y : Type} {n radix : ℕ}

/-! ## The encoding-to-hash bridge

`Bridge` relates an incomparable encoding to a tweakable hash. This section defines the two
games the reduction compares (`encodingProblem` and `hashProblem`), translates the encoding game's
transcript into the SM-rTCR history (`targetHistory`), and shows that a source win names an
SM-rTCR collision at the first witnessing record (`valid_implies_hash_collision`).
-/

/-- An incomparable encoding that is computed from one tweakable-hash output: the encoding of
`(msg, r)` at `ep` is `word` of the hash of `(msg, r)` under the tweak of `ep` when `accepts`
holds of that hash, and fails otherwise (`encode_eq`). -/
structure Bridge (PP M R E Tweak Y : Type) (n radix : ℕ) where
  /-- Randomized incomparable encoding connected to the message hash. -/
  enc : IncomparableEncoding PP M R E n radix
  /-- Tweakable message hash on message/randomizer pairs. -/
  th : TweakableHash PP Tweak (M × R) Y
  /-- Address of the message-hash computation for each epoch. -/
  epochToTweak : E → Tweak
  /-- Distinct epochs use distinct tweaks. -/
  epochToTweak_injective : Function.Injective epochToTweak
  /-- Test identifying hash outputs accepted by the encoding. -/
  accepts : Y → Bool
  /-- Codeword associated with each message-hash output. -/
  word : Y → Codeword n radix
  /-- Distinct hash outputs give distinct words. -/
  word_injective : Function.Injective word
  /-- The encoding succeeds exactly when the hash output is accepted, with that output's word. -/
  encode_eq : ∀ pp msg r ep,
    enc.encode pp msg r ep =
      if accepts (th.eval pp (epochToTweak ep) (msg, r)) then
        some (word (th.eval pp (epochToTweak ep) (msg, r))) else none

/-- The target-collision problem of `bridge.enc` with at most `p` records and `K` draws per query:
public parameters come from the hash's seed generator and randomizers are uniform. -/
@[expose] def encodingProblem [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) :
    TargetCollisionResistance.Problem PP M R E n radix where
  enc := bridge.enc
  paramGen := bridge.th.seedGen
  randomGen := $ᵗ R
  numRecords := p
  numRetries := K

/-- The SM-rTCR problem of `bridge.th` with predicate `bridge.accepts`, at the same capacities
`p` and `K` as `encodingProblem`. -/
@[expose] def hashProblem (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) :
    SM_DT_RTCR_Problem PP Tweak M R Y where
  th := bridge.th
  prop := bridge.accepts
  numTargets := p
  numRetries := K

/-- A successful source record contributes its randomizer; exhaustion remains an occupied slot. -/
@[expose] def targetRecord (bridge : Bridge PP M R E Tweak Y n radix)
    (entry : TargetCollisionResistance.Record M R E n radix) : Tweak × M × Option R :=
  (bridge.epochToTweak entry.epoch, entry.message, entry.result.map Prod.snd)

/-- The target history retains every eligible source query in its original order. -/
@[expose] def targetHistory (bridge : Bridge PP M R E Tweak Y n radix)
    (transcript : TargetCollisionResistance.Transcript M R E n radix) :
    SM_DT_RTCR_State Tweak M R := transcript.map (targetRecord bridge)

/-- Transcript conversion preserves the cap even when a query exhausted its retries. -/
theorem targetHistory_length (bridge : Bridge PP M R E Tweak Y n radix)
    (transcript : TargetCollisionResistance.Transcript M R E n radix) :
    (targetHistory bridge transcript).length = transcript.length := by
  simp [targetHistory]

/-- Each accepted target keeps its source index, including failed slots. -/
theorem targetHistory_getElem? (bridge : Bridge PP M R E Tweak Y n radix)
    (transcript : TargetCollisionResistance.Transcript M R E n radix) (index : ℕ) :
    (targetHistory bridge transcript)[index]? =
      (transcript[index]?).map (targetRecord bridge) := by
  simp [targetHistory]

/-- Injective epoch mapping makes repeated-epoch rejection agree with reserved tweaks. -/
theorem used_iff_tweakReserved (bridge : Bridge PP M R E Tweak Y n radix)
    (transcript : TargetCollisionResistance.Transcript M R E n radix) (ep : E) :
    TargetCollisionResistance.used transcript ep ↔
      TweakReserved Prod.fst (targetHistory bridge transcript) (bridge.epochToTweak ep) := by
  simp [TargetCollisionResistance.used, TweakReserved, targetHistory, targetRecord,
    bridge.epochToTweak_injective.eq_iff]

/-- The two challenge handlers reject the same full or reused query. -/
theorem rejected_iff_target_rejected [DecidableEq E]
    (bridge : Bridge PP M R E Tweak Y n radix) (p : ℕ)
    (transcript : TargetCollisionResistance.Transcript M R E n radix) (ep : E) :
    TargetCollisionResistance.rejected p transcript ep = true ↔
      p ≤ (targetHistory bridge transcript).length ∨
        TweakReserved Prod.fst (targetHistory bridge transcript) (bridge.epochToTweak ep) := by
  simp [TargetCollisionResistance.rejected, targetHistory_length,
    used_iff_tweakReserved bridge transcript ep]

/-- The retry loop of the encoding is the resampling loop of the SM-rTCR game with each returned
hash output mapped to its codeword. -/
theorem retry_eq_resample [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (pp : PP) (msg : M) (ep : E) :
    bridge.enc.retry ($ᵗ R) pp msg ep K =
      (SM_DT_RTCR_resample (hashProblem bridge p K) pp (bridge.epochToTweak ep) msg K).map
        (Option.map fun pair => (bridge.word pair.1, pair.2)) := by
  rw [SM_DT_RTCR_resample, IncomparableEncoding.retry, PFunctor.FreeM.map_eq_map,
    VCVio.Algorithms.FirstSuccess.map_runWith]
  congr 1
  funext r
  simp only [IncomparableEncoding.attempt, bridge.encode_eq, hashProblem]
  split_ifs with h <;> simp [h]

/-- A returned successful retry has the full word of its underlying hash evaluation. -/
theorem word_eq_of_mem_retry [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (pp : PP)
    (msg : M) (ep : E) (K : ℕ) (word : Codeword n radix) (r : R)
    (hreturned : some (word, r) ∈ support (bridge.enc.retry ($ᵗ R) pp msg ep K)) :
    word = bridge.word (bridge.th.eval pp (bridge.epochToTweak ep) (msg, r)) := by
  have hvalue := Retry.encode_eq_some_of_mem_retry _ _ pp msg ep K word r hreturned
  grind [bridge.encode_eq]

/-- The target index is the first source record that witnesses the submitted collision. If no
record witnesses it, the index is the out-of-range value `transcript.length`. -/
@[expose] def witnessIndex [DecidableEq M] [DecidableEq R] [DecidableEq E]
    (bridge : Bridge PP M R E Tweak Y n radix) (pp : PP)
    (transcript : TargetCollisionResistance.Transcript M R E n radix)
    (collision : M × R × E) : ℕ :=
  transcript.findIdx (witnesses bridge.enc pp collision)

/-- Every returned successful target word is the bridge's full word for the recorded hash output.
This is an invariant of the challenge simulation, not a property of arbitrary user data. -/
@[expose] def WellFormed (bridge : Bridge PP M R E Tweak Y n radix) (pp : PP)
    (transcript : TargetCollisionResistance.Transcript M R E n radix) : Prop :=
  ∀ entry ∈ transcript, ∀ word r, entry.result = some (word, r) →
    word = bridge.word (bridge.th.eval pp (bridge.epochToTweak entry.epoch)
      (entry.message, r))

/-- A well-formed source collision names an SM-rTCR target at the same issue index. -/
theorem valid_implies_hash_collision [DecidableEq M] [DecidableEq R] [DecidableEq E]
    [DecidableEq Y]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    (transcript : TargetCollisionResistance.Transcript M R E n radix)
    (collision : M × R × E) (hformed : WellFormed bridge pp transcript)
    (hwin : TargetCollisionResistance.valid bridge.enc pp transcript collision = true) :
    SM_DT_RTCR_IsCollision (hashProblem bridge p K) pp (targetHistory bridge transcript)
      (witnessIndex bridge pp transcript collision, collision.1, collision.2.1) = true := by
  have hindex : witnessIndex bridge pp transcript collision < transcript.length :=
    List.findIdx_lt_length_of_exists (List.any_eq_true.mp hwin)
  have hwitness : witnesses bridge.enc pp collision
      transcript[witnessIndex bridge pp transcript collision] = true :=
    List.findIdx_getElem (w := hindex)
  have hold := hformed _ (List.getElem_mem hindex)
  unfold witnesses at hwitness
  split at hwitness
  next word target r hvalue hresult =>
    obtain ⟨hep, rfl, hne⟩ := of_decide_eq_true hwitness
    rw [bridge.encode_eq, Option.ite_none_right_eq_some, Option.some_inj, hold _ _ hresult,
      bridge.word_injective.eq_iff, ← hep] at hvalue
    simp [SM_DT_RTCR_IsCollision, targetHistory_getElem?, hindex, targetRecord, hashProblem,
      hresult, hne.symm, hvalue.2]
  · contradiction

/-! ## The coupled run behind the encoding reduction

`liftedOracles` is the challenge oracle that `reduction` gives the source adversary: it forwards
each query to the SM-rTCR challenge oracle and maps the returned hash output to its codeword.
`sourceCoupledOracles` answers like the encoding game's challenge oracle and also keeps the
SM-rTCR history that the same query would produce.

The proof runs the source adversary once with `sourceCoupledOracles`. Its first projection is the
encoding game's run (`sourceCoupled_run_proj`), the SM-rTCR game's run of `reduction` equals it
(`nested_run_eq_source`), and the two histories stay related by `CoupledInv` on every outcome
(`sourceCoupled_run_preserves_inv`). All three are exact equalities of programs, so runs that fail
or never return are kept as they are.
-/

/-- Each source challenge query is forwarded to the corresponding hash challenge and its returned
word is lifted. `finish` records the query unless it is rejected, so an exhausted query keeps its
entry and a rejected one leaves the transcript unchanged. -/
@[expose, simps -isSimp] def challengeLift [DecidableEq E]
    (bridge : Bridge PP M R E Tweak Y n radix) (p : ℕ) :
    QueryImpl (TargetCollisionResistance.challengeSpec M R E n radix)
      (StateT (TargetCollisionResistance.Transcript M R E n radix)
        (OracleComp (unifSpec + SM_DT_RTCR_challengeSpec Tweak M R Y))) where
  toFun q := do
    let targetAnswer ← liftM ((unifSpec + SM_DT_RTCR_challengeSpec Tweak M R Y).query
      (.inr (bridge.epochToTweak q.2, q.1)))
    let answer := targetAnswer.map fun pair => (bridge.word pair.1, pair.2)
    modify fun s => (TargetCollisionResistance.finish p s q.1 q.2 answer).2
    return answer

/-- Private random queries pass through unchanged; challenge queries use `challengeLift`. -/
@[expose] def liftedOracles [DecidableEq E]
    (bridge : Bridge PP M R E Tweak Y n radix) (p : ℕ) :
    QueryImpl (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix)
      (StateT (TargetCollisionResistance.Transcript M R E n radix)
        (OracleComp (unifSpec + SM_DT_RTCR_challengeSpec Tweak M R Y))) :=
  (QueryImpl.ofLift unifSpec
    (OracleComp (unifSpec + SM_DT_RTCR_challengeSpec Tweak M R Y))).liftTarget
      (StateT (TargetCollisionResistance.Transcript M R E n radix)
        (OracleComp (unifSpec + SM_DT_RTCR_challengeSpec Tweak M R Y))) +
    challengeLift bridge p

/-- Flattening the nested source and hash challenge handlers exposes both ordered histories. -/
@[expose] noncomputable def coupledOracles [DecidableEq E] [DecidableEq Tweak]
    [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP) :
    QueryImpl (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix)
      (StateT (TargetCollisionResistance.Transcript M R E n radix ×
        SM_DT_RTCR_State Tweak M R) ProbComp) :=
  ((SM_DT_RTCR_oracles (hashProblem bridge p K) pp).mapStateTBase
    (liftedOracles bridge p)).flattenStateT

/-- A direct coupled source handler mirrors the encoding challenge and records the corresponding
hash target. The second history remains a projection of the first. -/
@[expose, simps -isSimp] def sourceCoupledChallenge [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP) :
    QueryImpl (TargetCollisionResistance.challengeSpec M R E n radix)
      (StateT (TargetCollisionResistance.Transcript M R E n radix ×
        SM_DT_RTCR_State Tweak M R) ProbComp) where
  toFun q := do
    let state ← get
    let transcript := state.1
    if TargetCollisionResistance.rejected p transcript q.2 then return none
    else
      let answer ← ((bridge.enc.retry ($ᵗ R) pp q.1 q.2 K :
        ProbComp (Option (Codeword n radix × R))) :
        StateT (TargetCollisionResistance.Transcript M R E n radix ×
          SM_DT_RTCR_State Tweak M R) ProbComp (Option (Codeword n radix × R)))
      let entry : TargetCollisionResistance.Record M R E n radix := ⟨q.2, q.1, answer⟩
      set (transcript ++ [entry], state.2 ++ [targetRecord bridge entry])
      return answer

/-- Private random draws have the same meaning in the direct coupled source game. -/
@[expose] def sourceCoupledOracles [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP) :
    QueryImpl (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix)
      (StateT (TargetCollisionResistance.Transcript M R E n radix ×
        SM_DT_RTCR_State Tweak M R) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) ProbComp) +
    sourceCoupledChallenge bridge p K pp

/-- The SM-rTCR state is the image `targetHistory` of the encoding transcript, and the transcript
is well formed. -/
@[expose] def CoupledInv (bridge : Bridge PP M R E Tweak Y n radix) (pp : PP)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) : Prop :=
  state.2 = targetHistory bridge state.1 ∧ WellFormed bridge pp state.1

/-- The two histories start empty and agree. -/
theorem coupledInv_empty (bridge : Bridge PP M R E Tweak Y n radix) (pp : PP) :
    CoupledInv bridge pp ([], []) := by
  simp [CoupledInv, targetHistory, WellFormed]

/-- Under the history relation, one source query and its hash simulation have identical
returned values and next states. -/
private theorem coupledOracles_eq_sourceCoupled_of_inv
    [DecidableEq E] [DecidableEq Tweak] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    (q : (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix).Domain)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) (hinv : CoupledInv bridge pp state) :
    (coupledOracles bridge p K pp q).run state =
      (sourceCoupledOracles bridge p K pp q).run state := by
  obtain ⟨transcript, _⟩ := state
  obtain ⟨rfl : _ = targetHistory bridge transcript, -⟩ := hinv
  rcases q with random | ⟨msg, ep⟩
  · simp [coupledOracles, liftedOracles, sourceCoupledOracles, SM_DT_RTCR_oracles,
      QueryImpl.simulateQ_add_liftM_query_left]
  · have hreject := rejected_iff_target_rejected bridge p transcript ep
    by_cases h : TargetCollisionResistance.rejected p transcript ep = true
    · simp [coupledOracles, liftedOracles, challengeLift_apply, sourceCoupledOracles,
        sourceCoupledChallenge_apply, SM_DT_RTCR_oracles, h, hreject.mp h,
        TargetCollisionResistance.finish, hashProblem]
    · simp [coupledOracles, liftedOracles, challengeLift_apply, sourceCoupledOracles,
        sourceCoupledChallenge_apply, SM_DT_RTCR_oracles, h, mt hreject.mpr h,
        TargetCollisionResistance.finish, hashProblem, retry_eq_resample bridge p K,
        targetRecord, Function.comp_def]

/-- Every query of the coupled source handler keeps the two histories aligned and the recorded words
correct. Random draws leave both histories unchanged. -/
private theorem sourceCoupledOracles_preservesInv [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP) :
    QueryImpl.PreservesInv (sourceCoupledOracles bridge p K pp) (CoupledInv bridge pp) := by
  refine .add (fun _ => StateT.preservesInv_monadLift _ _) ?_
  rintro ⟨msg, ep⟩ state hinv out hout
  by_cases hreject : TargetCollisionResistance.rejected p state.1 ep = true
  · obtain rfl : out = (none, state) := by simpa [sourceCoupledChallenge_apply, hreject] using hout
    exact hinv
  · obtain ⟨answer, hanswer, rfl⟩ : ∃ answer ∈ support (bridge.enc.retry ($ᵗ R) pp msg ep K),
        (answer, state.1 ++ [⟨ep, msg, answer⟩],
          state.2 ++ [targetRecord bridge ⟨ep, msg, answer⟩]) = out := by
      simpa [sourceCoupledChallenge_apply, hreject] using hout
    refine ⟨by simp [hinv.1, targetHistory], fun entry hmem word r hresult => ?_⟩
    rcases List.mem_append.mp hmem with hold | hnew
    · exact hinv.2 entry hold word r hresult
    · obtain rfl := List.mem_singleton.mp hnew
      exact word_eq_of_mem_retry bridge pp msg ep K word r (hresult ▸ hanswer)

/-- The coupled handler and the direct source handler give the same run of every program from
histories satisfying `CoupledInv`. This is an equality of computations, so exhausted queries and
missing mass are kept. -/
private theorem coupled_run_eq_source [DecidableEq E] [DecidableEq Tweak] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    {α : Type}
    (program : OracleComp (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix) α)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) (hinv : CoupledInv bridge pp state) :
    (simulateQ (coupledOracles bridge p K pp) program).run state =
      (simulateQ (sourceCoupledOracles bridge p K pp) program).run state := by
  simpa using (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _ (CoupledInv bridge pp) id
    (sourceCoupledOracles_preservesInv bridge p K pp)
    (fun q s hs => by simp [coupledOracles_eq_sourceCoupled_of_inv bridge p K pp q s hs])
    program state hinv).symm

/-- Forgetting the target history gives exactly the source challenge handler. -/
private theorem sourceCoupledOracles_proj [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    (q : (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix).Domain)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) :
    Prod.map id Prod.fst <$> (sourceCoupledOracles bridge p K pp q).run state =
      (TargetCollisionResistance.oracles (encodingProblem bridge p K) pp q).run state.1 := by
  cases q with
  | inl random =>
      simp [sourceCoupledOracles, TargetCollisionResistance.oracles]
  | inr query =>
      obtain ⟨msg, ep⟩ := query
      by_cases hreject : TargetCollisionResistance.rejected p state.1 ep = true <;>
        simp [sourceCoupledOracles, sourceCoupledChallenge_apply, TargetCollisionResistance.oracles,
          TargetCollisionResistance.challengeOracle_apply, TargetCollisionResistance.finish,
          encodingProblem, hreject]

/-- Source simulation is the first projection of the direct paired simulation. -/
theorem sourceCoupled_run_proj [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    {α : Type}
    (program : OracleComp (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix) α)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) :
    Prod.map id Prod.fst <$> (simulateQ (sourceCoupledOracles bridge p K pp) program).run state =
      (simulateQ (TargetCollisionResistance.oracles (encodingProblem bridge p K) pp)
        program).run state.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (sourceCoupledOracles_proj bridge p K pp) program state

/-- Every returned path of an adaptive source adversary retains the coupled history invariant. -/
theorem sourceCoupled_run_preserves_inv [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    {α : Type}
    (program : OracleComp (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix) α)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) (hinv : CoupledInv bridge pp state)
    (out : α × (TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R))
    (hout : out ∈ support ((simulateQ (sourceCoupledOracles bridge p K pp) program).run state)) :
    CoupledInv bridge pp out.2 :=
  OracleComp.simulateQ_run_preservesInv _ _ (sourceCoupledOracles_preservesInv bridge p K pp)
    program state hinv out hout

/-- Flattening the hash game around the source adversary yields the same coupled program from
empty histories. This equality includes both histories and every returned failure. -/
theorem nested_run_eq_source [DecidableEq E] [DecidableEq Tweak] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    {α : Type}
    (program : OracleComp (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix) α) :
    (simulateQ (SM_DT_RTCR_oracles (hashProblem bridge p K) pp)
      ((simulateQ (liftedOracles bridge p) program).run [])).run
        ([] : SM_DT_RTCR_State Tweak M R) =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (sourceCoupledOracles bridge p K pp) program).run ([], []) := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, ← coupledOracles,
    coupled_run_eq_source bridge p K pp program ([], []) (coupledInv_empty bridge pp)]

/-! ## The encoding target-collision bound

`reduction` turns an encoding target-collision adversary into an SM-rTCR adversary with the same
record and retry caps. Both experiments are rewritten as observations of one coupled run
(`runCoupled`), and every source win in that run is a hash win, which gives `advantage_le_hash`.
-/

/-- The hash adversary runs the source adversary under the translated challenge oracle, then
reports the index of the first record that the source collision hits (`witnessIndex`, out of range
when there is none) and the same candidate pair. -/
@[expose] def reduction [SampleableType R] [DecidableEq M] [DecidableEq R] [DecidableEq E]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    SM_DT_RTCR_Adversary (hashProblem bridge p K) where
  main pp := do
    let (collision, transcript) ←
      (simulateQ (liftedOracles bridge p) (source.find pp)).run []
    return (witnessIndex bridge pp transcript collision, collision.1, collision.2.1)

/-- The common returned sample keeps both ordered histories without conditioning on termination. -/
private def runCoupled [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    ProbComp (PP × ((M × R × E) ×
      (TargetCollisionResistance.Transcript M R E n radix × SM_DT_RTCR_State Tweak M R))) := do
  let pp ← bridge.th.seedGen
  let output ← (simulateQ (sourceCoupledOracles bridge p K pp) (source.find pp)).run ([], [])
  return (pp, output)

/-- Boolean source observation on the common returned sample. -/
private def sourceObservation [DecidableEq M] [DecidableEq R] [DecidableEq E]
    (bridge : Bridge PP M R E Tweak Y n radix)
    (result : PP × ((M × R × E) ×
      (TargetCollisionResistance.Transcript M R E n radix × SM_DT_RTCR_State Tweak M R))) : Bool :=
  let (pp, output) := result
  let (collision, state) := output
  TargetCollisionResistance.valid bridge.enc pp state.1 collision

/-- Boolean SM-rTCR observation on the same sample and first witnessing index. -/
private def targetObservation [DecidableEq M] [DecidableEq R] [DecidableEq E]
    [DecidableEq Y]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (result : PP × ((M × R × E) ×
      (TargetCollisionResistance.Transcript M R E n radix × SM_DT_RTCR_State Tweak M R))) : Bool :=
  let (pp, output) := result
  let (collision, state) := output
  SM_DT_RTCR_IsCollision (hashProblem bridge p K) pp state.2
    (witnessIndex bridge pp state.1 collision, collision.1, collision.2.1)

/-- Every returned source win is a target win at the selected issue index. False results and
missing mass are unrestricted, which is sufficient for the native measure inequality. -/
private theorem sourceObservation_implies_targetObservation
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [DecidableEq Y]
    [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K))
    (result : PP × ((M × R × E) ×
      (TargetCollisionResistance.Transcript M R E n radix × SM_DT_RTCR_State Tweak M R)))
    (hresult : result ∈ support (runCoupled bridge p K source))
    (hwin : sourceObservation bridge result = true) :
    targetObservation bridge p K result = true := by
  simp only [runCoupled, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hresult
  obtain ⟨pp, _, output, hrun, rfl⟩ := hresult
  obtain ⟨hhistory, hformed⟩ := sourceCoupled_run_preserves_inv bridge p K pp
    (source.find pp) ([], []) (coupledInv_empty bridge pp) output hrun
  simpa [targetObservation, hhistory] using
    valid_implies_hash_collision bridge p K pp output.2.1 output.1 hformed hwin

/-- The source Boolean experiment is the first-history observation of the common sample. -/
private theorem source_experiment_eq_coupled
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    TargetCollisionResistance.experiment source =
      sourceObservation bridge <$> runCoupled bridge p K source := by
  simp only [TargetCollisionResistance.experiment, runCoupled, map_bind, map_pure]
  refine bind_congr fun pp => ?_
  rw [← sourceCoupled_run_proj bridge p K pp (source.find pp) ([], [])]
  simp [encodingProblem, sourceObservation]

/-- The SM-rTCR experiment of the constructed adversary observes the same common sample. -/
private theorem target_experiment_eq_coupled
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [DecidableEq Tweak]
    [DecidableEq Y] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    SM_DT_RTCR_Experiment (reduction bridge p K source) =
      targetObservation bridge p K <$> runCoupled bridge p K source := by
  simp only [SM_DT_RTCR_Experiment, reduction, runCoupled, map_bind, map_pure, simulateQ_bind,
    StateT.run_bind, nested_run_eq_source]
  refine bind_congr fun pp => ?_
  simp [targetObservation]

/-- DKKW25 Lemmas 6 and 8: the encoding target-collision advantage of `source` is at most the
SM-rTCR advantage of `reduction source`, for every record cap `p` and retry cap `K`, including zero.
Both games sample the same public seed and draw randomizers uniformly. -/
theorem advantage_le_hash
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [DecidableEq Tweak]
    [DecidableEq Y] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    TargetCollisionResistance.advantage source ≤
      SM_DT_RTCR_Advantage (reduction bridge p K source) := by
  rw [TargetCollisionResistance.advantage, SM_DT_RTCR_Advantage, source_experiment_eq_coupled,
    target_experiment_eq_coupled, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (measurableSet_singleton true)
    fun result hresult => ?_
  by_cases hwin : sourceObservation bridge result = true
  · simp [hwin,
      sourceObservation_implies_targetObservation bridge p K source result hresult hwin]
  · simp [hwin]

end IncomparableEncoding.TargetCollisionReduction
