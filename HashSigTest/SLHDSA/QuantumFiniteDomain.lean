/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.WeightedRun
import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime.Budget
import HashSig.SLHDSA.SHAKE128s.Quantum.Runtime.Observer
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.FiniteDomain

/-!
# Out-of-window signing in a finite-domain quantum game

With an adversary window of zero bytes, two signing requests read the same two-byte key
around an intervening coherent query. The subsequent local branch can discard its state.
The analysis domain contains the signing key, and localization preserves every observation
of the forgery, signing transcript and source counts. The surviving branch wins with
probability one half and has the expected counts from each source, both in the wire
experiment and in the compiled shared-port run.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

private def testRequest : Message := ⟨[17], []⟩

private def testScheme : Game.ExternalScheme FIPS205.Answer Unit Unit where
  keygen := pure ((), ())
  sign _ _ := do
    let _ ← (Game.World FIPS205.Answer).query (.inr [17, 42])
    return some [99]
  verify _ _ _ := pure true

private noncomputable def testAdversary : Adversary 0 Unit Unit where
  initial := SubState.basis ((⟨0, fun i => i.elim0⟩, Vector.replicate _ 0), ())
  main _ :=
    .sign testRequest fun _ => .hash <| .sign testRequest fun _ =>
      .act (SubInstrument.uniform (Fin 2) _) fun b =>
        if b = 0 then .act (SubInstrument.fail (α := Fin 1)) fun _ =>
          .finish ⟨testRequest, []⟩
        else .finish ⟨testRequest, [5]⟩

private theorem testSigner_outsideWindow :
    [17, 42] ∈ analysisDomain testScheme testAdversary := by
  classical
  let keygen := Game.countAllHashes testScheme.keygen
  let next := fun z : (Unit × Unit) × ℕ => (testAdversary.main z.1.2).rawKeys testScheme z.1 []
  have hs : (((), ()), 0) ∈ support keygen := by
    change (((), ()), 0) ∈ support (Game.countAllHashes (pure ((), ()) :
      OracleComp (Game.World FIPS205.Answer) _))
    rw [countHashes_pure]
    simp only [mem_support_pure_iff]
  have hnext : next (((), ()), 0) ⊆ analysisDomain testScheme testAdversary :=
    (subset_phaseKeys_of_mem_support keygen next hs).trans Finset.subset_union_right
  apply hnext
  change [17, 42] ∈ phaseKeys
    (Game.countAllHashes (Game.runPhase testScheme ()
      (liftM ((Game.World FIPS205.Answer + Game.SigningSpec).query (.inr testRequest))) [])) _
  apply Finset.mem_union_left
  rw [mem_possibleRandomOracleKeys]
  let raw := Game.World FIPS205.Answer
  let read : OracleComp raw FIPS205.Answer := liftM (raw.query (.inr [17, 42]))
  have countRead : Game.countAllHashes (liftM ((Game.World FIPS205.Answer).query
        (.inr [17, 42]))) = read >>= fun y => pure (y, 1) := by
    exact countHashes_read [17, 42]
  have countRun :
      Game.countAllHashes (Game.runPhase testScheme ()
        (liftM ((Game.World FIPS205.Answer + Game.SigningSpec).query (.inr testRequest))) []) =
        read >>= fun _ => pure ((((some [99], Game.Counts.single .signing 1),
          [⟨testRequest, some [99]⟩]), 1)) := by
    rw [Game.runPhase_query_sign]
    simp only [testScheme, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind,
      countHashes_bind, countRead, countHashes_pure, add_zero]
    rfl
  rw [countRun]
  exact ((allQueriesSatisfy_query_bind_iff _ _ _).mp
    (allQueriesSatisfy_possibleQueryKeys _)).1

/-- The signer's two-byte key cannot be queried coherently in a zero-byte window. -/
theorem signerKey_outside_zero_window : ¬ ∃ x : Address 0, x.bytes = [17, 42] := by
  rintro ⟨x, hx⟩
  have hlen : x.1.val = 2 := by simpa [Address.bytes] using congrArg List.length hx
  have hwin := x.1.isLt
  omega

example (event : Result → ℝ≥0∞) :
    experimentRestricted testScheme testAdversary (analysisDomain testScheme testAdversary)
        Finset.Subset.rfl event =
      experiment testScheme testAdversary event :=
  experimentRestricted_eq_experiment _ _ _ _ _

example (event : Result → ℝ≥0∞) :
    letI : MeasurableSpace WeightedResult := ⊤
    let domain := analysisDomain testScheme testAdversary
    experiment testScheme testAdversary event =
      ∫⁻ z, z.score event ∂𝒟[do
        let table ← $ᵗ (domain → FIPS205.Answer)
        weightedExperimentAt testScheme testAdversary domain Finset.Subset.rfl table] :=
  experiment_eq_lintegral_fixed_table testScheme testAdversary event _ Finset.Subset.rfl

/-- Two one-hash signatures and one coherent call cost three physical port queries. -/
example : (Runtime.compile (E := QReg.of Unit) testScheme testAdversary).IsQueryBound
    fun _ => 3 := by
  refine Runtime.compile_budget (E := QReg.of Unit) testScheme testAdversary 1 2 0 1 0 ?_ ?_ ?_ ?_
  · intro pk
    simp only [testAdversary, Program.sign, Program.Within]
    refine ⟨0, by decide, 1, by decide, ?_, ?_, fun _ => ?_⟩
    · simp [SignatureAlg.IsHashQuery]
    · simp [SignatureAlg.IsSignQuery]
    refine ⟨by decide, 0, by decide, 1, by decide, ?_, ?_, fun _ i => ?_⟩
    · simp [SignatureAlg.IsHashQuery]
    · simp [SignatureAlg.IsSignQuery]
    split <;> simp [Program.Within]
  · simp [testScheme, Runtime.HashBound]
  · intro sk msg
    simp [testScheme, Runtime.HashBound]
  · intro pk msg sig
    simp [testScheme, Runtime.HashBound]

private theorem observe_const {α : Type} (cache : Cache)
    (program : OracleComp (Game.World FIPS205.Answer) α) (value : ℝ≥0∞) :
    observe cache program (fun _ _ => value) = value := by
  unfold observe
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

private def countedWin (z : Result) : ℝ≥0∞ :=
  if Game.Wins z.1 ∧ z.2 .sign = 2 ∧ z.2 .signer = 2 ∧ z.2 .hash = 1 ∧
      z.2 .keygen = 0 ∧ z.2 .verifier = 0 then 1 else 0

-- Half the mass wins with the expected counts. This also detects a lost or biased branch.
private theorem experiment_countedWin : experiment testScheme testAdversary countedWin = 1 / 2 := by
  classical
  let x : Address 0 := ⟨0, fun i => i.elim0⟩
  let read : OracleComp (Game.World FIPS205.Answer) FIPS205.Answer :=
    liftM ((Game.World FIPS205.Answer).query (.inr [17, 42]))
  have read_count : Game.countAllHashes read = read >>= fun y => pure (y, 1) := by
    exact countHashes_read [17, 42]
  have verify_count :
      Game.countQueries (fun i => Game.Counts.single .verification (Game.hashCost i))
        (pure true : OracleComp (Game.World FIPS205.Answer) Bool) = pure (true, 0) := by
    simp [Game.countQueries]
  have gate (H : Address 0 → FIPS205.Answer) :
      ((SubInstrument.relabel (queryPerm H)).frame Unit).post
          (SubState.basis ((x, Vector.replicate _ 0), ())) () =
        SubState.basis ((x, H x), ()) := by
    rw [SubInstrument.frame_relabel, SubInstrument.post_relabel_basis]
    have hx : xorAnswer (Vector.replicate _ 0) (H x) = H x := by
      ext i hi
      simp [xorAnswer]
    change SubState.basis ((x, xorAnswer _ _), ()) = _
    rw [hx]
  have lose (ρ : SubState (Workspace 0 Unit)) (i : Fin 1) :
      ENNReal.ofReal
        ((SubInstrument.fail (B := Workspace 0 Unit) (α := Fin 1)).post ρ i).matrix.trace.re =
        0 := by
    rw [DSubInstrument.matrix_post, DSubInstrument.branch_fail]
    simp
  have half (w : Workspace 0 Unit) (i : Fin 2) :
      ENNReal.ofReal ((SubInstrument.uniform (Fin 2) _).post (SubState.basis w) i).matrix.trace.re =
        1 / 2 := by
    rw [DSubInstrument.matrix_post, SubInstrument.branch_uniform_apply]
    norm_num [Matrix.trace_smul, SubState.trace_basis, ENNReal.ofReal_div_of_pos]
  dsimp only [read] at read_count
  dsimp only [x] at gate
  simp only [experiment, testAdversary, testScheme, countHashes_pure, observe_pure,
    Program.eval_sign, countHashes_bind, add_zero, observe_bind, Program.eval.eq_3,
    Program.eval.eq_4, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 from by decide, Program.eval.eq_1, verify_count]
  simp only [read_count, observe_bind, observe_pure]
  simp only [lose, zero_mul, Finset.sum_const_zero, zero_add, gate, half]
  norm_num [countedWin, Game.Wins, Game.Fresh, Game.sourceCounts, Game.Counts.single,
    Pi.single_apply, observe_const]

example :
    experimentRestricted testScheme testAdversary (analysisDomain testScheme testAdversary)
        Finset.Subset.rfl countedWin = 1 / 2 :=
  (experimentRestricted_eq_experiment _ _ _ _ _).trans experiment_countedWin

example :
    letI : MeasurableSpace WeightedResult := ⊤
    let domain := analysisDomain testScheme testAdversary
    ∫⁻ z, z.score countedWin ∂𝒟[do
        let table ← $ᵗ (domain → FIPS205.Answer)
        weightedExperimentAt testScheme testAdversary domain Finset.Subset.rfl table] = 1 / 2 :=
  (experiment_eq_lintegral_fixed_table testScheme testAdversary countedWin _
    Finset.Subset.rfl).symm.trans experiment_countedWin

-- The compiled shared-port run keeps the winning mass. Changing the compiled program, the
-- port semantics or the counts it reports breaks this equality.
example :
    letI : AddCommGroup FIPS205.Answer := answerXorGroup
    letI : MeasurableSpace (analysisDomain testScheme testAdversary → FIPS205.Answer) := ⊤
    ∫⁻ table, Runtime.observeResult
        ((additiveOracleRuntime table).run₂ .instruments
          (Runtime.compile (E := QReg.of Unit) testScheme testAdversary))
        (testAdversary.initial.prod (additiveOracleRuntime table).init) countedWin
        ∂𝒟[$ᵗ (analysisDomain testScheme testAdversary → FIPS205.Answer)] = 1 / 2 :=
  (Runtime.experiment_eq_runtime (E := QReg.of Unit) testScheme testAdversary
    countedWin).symm.trans experiment_countedWin

-- The reference evaluator preserves both the event and the counted query budget.
example :
    letI : AddCommGroup FIPS205.Answer := answerXorGroup
    letI : MeasurableSpace Result := ⊤
    ∫⁻ z, countedWin z ∂qromEvalDist₂ .instruments
        (Runtime.compile (E := QReg.of Unit) testScheme testAdversary)
        testAdversary.initial = 1 / 2 :=
  (Runtime.experiment_eq_lintegral_qromEvalDist₂ (E := QReg.of Unit) testScheme testAdversary
    countedWin).symm.trans experiment_countedWin

end SLHDSA.SHAKE128s.QuantumGame
