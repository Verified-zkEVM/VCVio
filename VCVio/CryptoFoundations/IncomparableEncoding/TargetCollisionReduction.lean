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
  have hvalue := IncomparableEncoding.Retry.encode_eq_some_of_mem_retry
    bridge.enc ($ᵗ R) pp msg ep K word r hreturned
  rw [bridge.encode_eq] at hvalue
  split_ifs at hvalue
  exact Option.some.inj hvalue.symm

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
  have hexists := List.any_eq_true.mp hwin
  have hindex : witnessIndex bridge pp transcript collision < transcript.length :=
    List.findIdx_lt_length_of_exists hexists
  let entry := transcript[witnessIndex bridge pp transcript collision]
  have hwitness : witnesses bridge.enc pp collision entry = true :=
    List.findIdx_getElem (w := hindex)
  have hslot : (targetHistory bridge transcript)[witnessIndex bridge pp transcript collision]? =
      some (targetRecord bridge entry) := by
    rw [targetHistory_getElem?, List.getElem?_eq_getElem hindex]
    rfl
  cases hvalue : bridge.enc.encode pp collision.1 collision.2.1 collision.2.2 with
  | none => simp [witnesses, hvalue] at hwitness
  | some candidateWord =>
      cases hresult : entry.result with
      | none => simp [witnesses, hvalue, hresult] at hwitness
      | some result =>
          rcases result with ⟨targetWord, targetRandomizer⟩
          have hconditions : entry.epoch = collision.2.2 ∧
              targetWord = candidateWord ∧
              (entry.message, targetRandomizer) ≠ (collision.1, collision.2.1) := by
            simpa only [witnesses, hvalue, hresult, decide_eq_true_eq] using hwitness
          have hold := hformed entry (List.getElem_mem hindex) targetWord targetRandomizer hresult
          have hnew : candidateWord = bridge.word
              (bridge.th.eval pp (bridge.epochToTweak collision.2.2)
                (collision.1, collision.2.1)) := by
            rw [bridge.encode_eq] at hvalue
            split_ifs at hvalue; simp_all
          have hhash : bridge.th.eval pp (bridge.epochToTweak entry.epoch)
              (entry.message, targetRandomizer) =
              bridge.th.eval pp (bridge.epochToTweak entry.epoch)
                (collision.1, collision.2.1) := by
            apply bridge.word_injective
            rw [← hold, hconditions.2.1, hnew, hconditions.1]
          simp [SM_DT_RTCR_IsCollision, hslot, targetRecord, hashProblem,
            hresult, hconditions.2.2.symm, hhash]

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
  constructor
  · rfl
  · simp [WellFormed]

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
  cases q with
  | inl random =>
      have hsimple :
          (fun answer => (answer.1, state.1, answer.2)) <$>
            (SM_DT_RTCR_oracles (hashProblem bridge p K) pp (.inl random)).run state.2 =
          (fun answer => (answer, state)) <$> (unifSpec.query random : ProbComp _) := by
        simp [SM_DT_RTCR_oracles, QueryImpl.ofLift_eq_id']
      change (fun answer => (answer.1, state.1, answer.2)) <$>
          (SM_DT_RTCR_oracles (hashProblem bridge p K) pp (.inl random)).run state.2 =
        (fun answer => (answer, state)) <$> (unifSpec.query random : ProbComp _)
      exact hsimple
  | inr query =>
      rcases query with ⟨msg, ep⟩
      have hreject :
          (p ≤ state.2.length ∨
            TweakReserved Prod.fst state.2 (bridge.epochToTweak ep)) ↔
            TargetCollisionResistance.rejected p state.1 ep = true := by
        rw [hinv.1, ← rejected_iff_target_rejected bridge p state.1 ep]
      by_cases h : TargetCollisionResistance.rejected p state.1 ep = true
      · have ht := hreject.mpr h
        simp [coupledOracles, liftedOracles, challengeLift, sourceCoupledOracles,
          sourceCoupledChallenge, SM_DT_RTCR_oracles, SM_DT_RTCR_challengeOracle,
          QueryImpl.mapStateTBase, QueryImpl.flattenStateT, h, ht,
          TargetCollisionResistance.finish, hashProblem]
      · have ht : ¬ (p ≤ state.2.length ∨
            TweakReserved Prod.fst state.2 (bridge.epochToTweak ep)) := by
          intro ht
          exact h (hreject.mp ht)
        have hsimple :
            (fun answer : Option (Y × R) =>
              (answer.map fun pair => (bridge.word pair.1, pair.2),
                state.1 ++ [⟨ep, msg, answer.map fun pair => (bridge.word pair.1, pair.2)⟩],
                state.2 ++ [(bridge.epochToTweak ep, msg, answer.map Prod.snd)])) <$>
              SM_DT_RTCR_resample (hashProblem bridge p K) pp
                (bridge.epochToTweak ep) msg K =
            (fun answer : Option (Codeword n radix × R) =>
              (answer, state.1 ++ [⟨ep, msg, answer⟩],
                state.2 ++ [targetRecord bridge ⟨ep, msg, answer⟩])) <$>
              bridge.enc.retry ($ᵗ R) pp msg ep K := by
          rw [retry_eq_resample bridge p K pp msg ep]
          simp only [PFunctor.FreeM.map_eq_map, Functor.map_map,
            hashProblem, targetRecord]
          simp [Option.map_map, Function.comp_def]
        simpa [coupledOracles, liftedOracles, challengeLift, sourceCoupledOracles,
          sourceCoupledChallenge, SM_DT_RTCR_oracles, SM_DT_RTCR_challengeOracle,
          QueryImpl.mapStateTBase, QueryImpl.flattenStateT, h, ht,
          TargetCollisionResistance.finish, hashProblem] using hsimple

/-- The direct challenge handler maintains history alignment and full-word correctness on every
returned path. Missing execution mass contributes no path and is left unchanged. -/
private theorem sourceCoupledChallenge_preserves_inv [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    (q : M × E)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) (hinv : CoupledInv bridge pp state)
    (out : Option (Codeword n radix × R) ×
      (TargetCollisionResistance.Transcript M R E n radix ×
        SM_DT_RTCR_State Tweak M R))
    (hout : out ∈ support ((sourceCoupledChallenge bridge p K pp q).run state)) :
    CoupledInv bridge pp out.2 := by
  rcases q with ⟨msg, ep⟩
  by_cases hreject : TargetCollisionResistance.rejected p state.1 ep = true
  · have hrun : (sourceCoupledChallenge bridge p K pp (msg, ep)).run state =
        pure (none, state) := by simp [sourceCoupledChallenge, hreject]
    rw [hrun] at hout
    have heq := (mem_support_pure_iff _ _).mp hout
    subst out
    exact hinv
  · have hrun : (sourceCoupledChallenge bridge p K pp (msg, ep)).run state =
        bridge.enc.retry ($ᵗ R) pp msg ep K >>= fun answer =>
          pure (answer, (state.1 ++ [⟨ep, msg, answer⟩],
            state.2 ++ [targetRecord bridge ⟨ep, msg, answer⟩])) := by
      simp [sourceCoupledChallenge, hreject]
    rw [hrun] at hout
    obtain ⟨answer, hanswer, hreturned⟩ := (mem_support_bind_iff _ _ _).mp hout
    have heq := (mem_support_pure_iff _ _).mp hreturned
    subst out
    constructor
    · simp [hinv.1, targetHistory]
    · intro entry hmem word r hresult
      rcases List.mem_append.mp hmem with hold | hnew
      · exact hinv.2 entry hold word r hresult
      · have hentry : entry = (⟨ep, msg, answer⟩ :
            TargetCollisionResistance.Record M R E n radix) := by
          simpa using hnew
        subst entry
        have hanswer' : answer = some (word, r) := hresult
        subst answer
        exact word_eq_of_mem_retry bridge pp msg ep K word r hanswer

/-- Ordinary random draws leave both histories alone; the challenge case uses the preceding
invariant lemma. -/
private theorem sourceCoupledOracles_preserves_inv [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    (q : (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix).Domain)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) (hinv : CoupledInv bridge pp state)
    (out : (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix).Range q ×
      (TargetCollisionResistance.Transcript M R E n radix ×
        SM_DT_RTCR_State Tweak M R))
    (hout : out ∈ support ((sourceCoupledOracles bridge p K pp q).run state)) :
    CoupledInv bridge pp out.2 := by
  cases q with
  | inl random =>
      have hrun : (sourceCoupledOracles bridge p K pp (.inl random)).run state =
          (fun answer => (answer, state)) <$> (unifSpec.query random : ProbComp _) := by
        rfl
      rw [hrun] at hout
      simp only [support_map, Set.mem_image] at hout
      obtain ⟨answer, _, heq⟩ := hout
      subst out
      exact hinv
  | inr query =>
      exact sourceCoupledChallenge_preserves_inv bridge p K pp query state hinv out hout

/-- Adaptive source and target simulations agree on the full paired state from an aligned
starting point. The theorem is an equality of partial computations, so returned failure and
unreturned mass are retained. -/
private theorem coupled_run_eq_source [DecidableEq E] [DecidableEq Tweak] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    {α : Type}
    (program : OracleComp (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix) α)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) (hinv : CoupledInv bridge pp state) :
    (simulateQ (coupledOracles bridge p K pp) program).run state =
      (simulateQ (sourceCoupledOracles bridge p K pp) program).run state := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value => rfl
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        OracleQuery.input_query, id_map, StateT.run_bind]
      rw [coupledOracles_eq_sourceCoupled_of_inv bridge p K pp q state hinv]
      apply bind_congr_of_forall_mem_support
      intro output houtput
      exact ih output.1 output.2
        (sourceCoupledOracles_preserves_inv bridge p K pp q state hinv output houtput)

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
      rcases query with ⟨msg, ep⟩
      change _ = (TargetCollisionResistance.challengeOracle (encodingProblem bridge p K) pp
        (msg, ep)).run state.1
      by_cases hlen : p ≤ state.1.length
      · rw [TargetCollisionResistance.challengeOracle_run_of_full
          (prob := encodingProblem bridge p K) hlen]
        simp [sourceCoupledOracles, sourceCoupledChallenge, TargetCollisionResistance.rejected,
          hlen]
      by_cases hused : TargetCollisionResistance.used state.1 ep
      · rw [TargetCollisionResistance.challengeOracle_run_of_reused hused]
        simp [sourceCoupledOracles, sourceCoupledChallenge, TargetCollisionResistance.rejected,
          hused]
      · rw [TargetCollisionResistance.challengeOracle_run_of_fresh
          (prob := encodingProblem bridge p K) (Nat.lt_of_not_le hlen) hused]
        simp [sourceCoupledOracles, sourceCoupledChallenge, TargetCollisionResistance.rejected,
          encodingProblem, hlen, hused]

/-- Source simulation is the first projection of the direct paired simulation. -/
theorem sourceCoupled_run_proj [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ) (pp : PP)
    {α : Type}
    (program : OracleComp (unifSpec + TargetCollisionResistance.challengeSpec M R E n radix) α)
    (state : TargetCollisionResistance.Transcript M R E n radix ×
      SM_DT_RTCR_State Tweak M R) :
    Prod.map id Prod.fst <$> (simulateQ (sourceCoupledOracles bridge p K pp) program).run state =
      (simulateQ (TargetCollisionResistance.oracles (encodingProblem bridge p K) pp)
        program).run state.1 := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (sourceCoupledOracles bridge p K pp)
    (TargetCollisionResistance.oracles (encodingProblem bridge p K) pp)
    Prod.fst (sourceCoupledOracles_proj bridge p K pp) program state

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
  OracleComp.simulateQ_run_preservesInv (sourceCoupledOracles bridge p K pp) (CoupledInv bridge pp)
    (fun q state hinv out hout =>
      sourceCoupledOracles_preserves_inv bridge p K pp q state hinv out hout)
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
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  change (fun result => ((result.1, result.2.1), result.2.2)) <$>
      (simulateQ (coupledOracles bridge p K pp) program).run ([], []) = _
  rw [coupled_run_eq_source bridge p K pp program ([], [])
    (coupledInv_empty bridge pp)]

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
  unfold runCoupled at hresult
  obtain ⟨pp, _, hrest⟩ := support_bind_exists hresult
  obtain ⟨output, hrun, hpure⟩ := support_bind_exists hrest
  have heq := (mem_support_pure_iff _ _).mp hpure
  subst result
  have hinv := sourceCoupled_run_preserves_inv bridge p K pp
    (source.find pp) ([], []) (coupledInv_empty bridge pp) output hrun
  have htarget := valid_implies_hash_collision bridge p K pp output.2.1 output.1
    hinv.2 (by simpa [sourceObservation] using hwin)
  simpa [targetObservation, hinv.1] using htarget

/-- The source Boolean experiment is the first-history observation of the common sample. -/
private theorem source_experiment_eq_coupled
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    TargetCollisionResistance.experiment source =
      sourceObservation bridge <$> runCoupled bridge p K source := by
  unfold TargetCollisionResistance.experiment runCoupled sourceObservation
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  apply congrArg (fun (f : PP → ProbComp Bool) => bridge.th.seedGen >>= f)
  funext pp
  rw [← sourceCoupled_run_proj bridge p K pp (source.find pp) ([], [])]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

/-- The SM-rTCR experiment of the constructed adversary observes the same common sample. -/
private theorem target_experiment_eq_coupled
    [DecidableEq M] [DecidableEq R] [DecidableEq E] [DecidableEq Tweak]
    [DecidableEq Y] [SampleableType R]
    (bridge : Bridge PP M R E Tweak Y n radix) (p K : ℕ)
    (source : TargetCollisionResistance.Adversary (encodingProblem bridge p K)) :
    SM_DT_RTCR_Experiment (reduction bridge p K source) =
      targetObservation bridge p K <$> runCoupled bridge p K source := by
  unfold SM_DT_RTCR_Experiment reduction runCoupled targetObservation
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  apply congrArg (fun (f : PP → ProbComp Bool) => bridge.th.seedGen >>= f)
  funext pp
  rw [nested_run_eq_source bridge p K pp (source.find pp)]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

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
  unfold TargetCollisionResistance.advantage SM_DT_RTCR_Advantage
  rw [source_experiment_eq_coupled bridge p K source,
    target_experiment_eq_coupled bridge p K source]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  apply OracleComp.evalDist_bind_apply_mono_of_support
    (runCoupled bridge p K source)
    (fun result => pure (sourceObservation bridge result))
    (fun result => pure (targetObservation bridge p K result))
    (measurableSet_singleton true)
  intro result hresult
  by_cases hwin : sourceObservation bridge result = true
  · have htarget := sourceObservation_implies_targetObservation
      bridge p K source result hresult hwin
    simp [hwin, htarget]
  · have hlose : sourceObservation bridge result = false := by
      cases h : sourceObservation bridge result <;> simp_all
    simp [hlose]

end IncomparableEncoding.TargetCollisionReduction
