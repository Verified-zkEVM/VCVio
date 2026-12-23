/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
import HashSig.GXMSS.Interval.Filler.Sampling
public import HashSig.GXMSS.Security.Interval.Auxiliary.FillerOpening
import HashSig.GXMSS.Security.Interval.Auxiliary.FillerTargets
import HashSig.GXMSS.Security.Interval.Auxiliary.Interaction
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTPRE
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTUD
import VCVio.EvalDist.IndepProductMeasure

/-!
# A forgery that opens a filler breaks undetectability or preimage resistance

For one family of frontier nodes, `udAdversary` and `preAdversary` play the SM-DT-UD and
SM-DT-PRE games of the scheme's hash on that family's inputs. Each registers the family's nodes as
targets before the public seed is revealed, uses the answers as that family's fillers, samples the
other family's fillers itself, and runs the forger. The first reports whether the forgery opens a
filler of the family (`openingEvent`); the second returns the opened target and the input found.

`prEvent_openingEvent_le_advantages` bounds the probability that a forgery against the interval
scheme opens a filler of the family by the sum of the two advantages. With real answers the
fillers are hashes of hidden uniform inputs and an opening is a preimage; with ideal answers they
are uniform, as in the scheme.

The interval scheme and this step of its proof are not in DKKW25 (ePrint 2025/055), whose scheme
has no inactive epochs. The step follows the pattern of that paper's chain argument: replace a
uniform digest by the hash of a hidden uniform input, then read a forgery as a preimage.
-/

public section

namespace GXMSS.Interval.Filler

open GXMSS.IntervalMerkle GXMSS.Interval SyncSignatureAlg OracleSpec OracleComp TweakableHash

variable {PP T X H M R : Type} {h w v : ℕ}

section problems

variable [SampleableType H] (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h)))
  (f : Family)

/-- Undetectability of the scheme's hash on the inputs of family `f`, with one target for each
frontier node of the family. -/
@[expose, reducible] noncomputable def udProblem :
    SM_DT_UD_Problem Empty PP T X (Input f H v) H :=
  .standalone P.thf (embed P f) (embed P f).injective ($ᵗ Input f H v) ($ᵗ H)
    (targetCapacity f I)

/-- Preimage resistance of the scheme's hash on the inputs of family `f`, with one target for
each frontier node of the family. -/
@[expose, reducible] def preProblem : SM_DT_PRE_Problem Empty PP T X (Input f H v) H :=
  .standalone P.thf (embed P f) (embed P f).injective (targetCapacity f I)

end problems

section setup

variable (f : Family) (I : NonemptyInterval (Fin (2 ^ h)))

/-- The table whose value at each target is the entry of `ys` at the target's position, when
`ys` has one entry for each target. -/
private def tableOfList (ys : List H) : Option (Target f I → H) :=
  if hc : ys.length = targetCapacity f I then
    some fun n => ys[targetIndex n]'(hc ▸ targetIndex_lt n)
  else none

private theorem tableOfList_map (g : Target f I → H) :
    tableOfList f I ((targetList f I).map g) = some g := by
  have hc : ((targetList f I).map g).length = targetCapacity f I := by simp
  simp only [tableOfList, hc, ↓reduceDIte]
  congr 1
  funext n
  have h : ((targetList f I).map g)[targetIndex n]? = some (g n) := by simp
  rw [List.getElem?_eq_getElem (hc ▸ targetIndex_lt n)] at h
  exact Option.some.inj h

variable [SampleableType H]

/-- The fillers a reduction uses once the selected family's answers are known: the answers for
the selected family, and its own samples for the other family. -/
private noncomputable def complete (answers : Option (List H)) :
    ProbComp (Option (Fillers I H)) :=
  match answers.bind (tableOfList f I) with
  | none => pure none
  | some g => (fun other => some (assemble f I g other)) <$> sampleTable f.other I

private theorem complete_some_map (g : Target f I → H) :
    complete f I (some ((targetList f I).map g)) =
      (fun other => some (assemble f I g other)) <$> sampleTable f.other I := by
  simp [complete, tableOfList_map]

/-- Register the targets with `register`, then complete the fillers. -/
private noncomputable def setup {ι : Type} {spec : OracleSpec ι}
    (register : OracleComp (unifSpec + spec) (Option (List H))) :
    OracleComp (unifSpec + spec) (Option (Fillers I H)) := do
  let answers ← register
  liftComp (complete f I answers) _

end setup

variable [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
  [DecidableEq (GXMSS.Signature R H h v)]
  (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
  (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
  (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
    (GXMSS.Signature R H h v)) (f : Family)

/-- Run the forger on the given fillers and report whether its forgery opens a filler of family
`f`. -/
private noncomputable def observe (pp : PP) (fillers : Fillers I H) : ProbComp Bool := do
  let out ← view P enc K I A pp fillers
  pure (openingEvent P enc K I f pp fillers out)

/-- The undetectability adversary: register the nodes of family `f` as targets, use the answers
as their fillers, and report whether the forgery opens one of them. -/
noncomputable def udAdversary : SM_DT_UD_Adversary (udProblem P I f) where
  State := Option (Fillers I H)
  pick := setup f I (SM_DT_UD_registerTargets (udProblem P I f) ((targetList f I).map (tweak P)))
  distinguish state pp := match state with
    | none => pure false
    | some fillers => observe P enc K I A f pp fillers

/-- The preimage adversary: register the nodes of family `f` as targets, use the answers as
their fillers, and return the position of the target the forgery opens together with the input
found. Without an opening it names the position after the last target, with a sampled input. -/
noncomputable def preAdversary : SM_DT_PRE_Adversary (preProblem P I f) where
  State := Option (Fillers I H)
  choose := setup f I
    (SM_DT_PRE_registerTargets (preProblem P I f) ((targetList f I).map (tweak P)))
  invert state pp := do
    let result ← match state with
      | none => pure none
      | some fillers => do
        let out ← view P enc K I A pp fillers
        pure (extractFillerOpening P enc K I f pp fillers out)
    match result with
    | some (n, input) => pure (targetIndex n, input)
    | none => do
      let input ← $ᵗ Input f H v
      pure (targetCapacity f I, input)

/-- The experiment both games reduce to: the selected family's fillers come from `table`, the
other family's are uniform. -/
private noncomputable def hybrid (table : PP → ProbComp (Target f I → H)) : ProbComp Bool := do
  let pp ← P.thf.seedGen
  let selected ← table pp
  let other ← sampleTable f.other I
  observe P enc K I A f pp (assemble f I selected other)

/-- In either world the undetectability experiment is the hybrid whose selected fillers are the
world's responses at the targets' tweaks. -/
private theorem udExperiment_evalDistEq_hybrid [DecidableEq T] (world : SM_DT_UD_World) :
    SM_DT_UD_Experiment world (udAdversary P enc K I A f) =ᵈ
      hybrid P enc K I A f fun pp =>
        Fintype.mPi fun n => SM_DT_UD_response world (udProblem P I f) pp (tweak P n) := by
  have hrun (pp : PP) :
      (simulateQ (SM_DT_UD_oracles world (udProblem P I f) pp)
        (udAdversary P enc K I A f).pick).run ([], []) = (do
          let ys ← ((targetList f I).map (tweak P)).mapM
            (SM_DT_UD_response world (udProblem P I f) pp)
          let state ← complete f I (some ys)
          pure (state, ((targetList f I).map (tweak P), []))) := by
    simp only [udAdversary, setup, simulateQ_bind, StateT.run_bind]
    rw [SM_DT_UD_registerTargets_run_of_fresh _ (nodup_map_tweak_targetList P f I)
      (by simp [TweakFresh, TweakReserved])
      (by simp only [List.length_nil, zero_add, List.length_map, length_targetList]; exact le_rfl)]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
      SM_DT_UD_oracles_run_liftComp, List.nil_append]
  unfold SM_DT_UD_Experiment hybrid
  refine EvalDistEq.bind_right _ fun pp => ?_
  simp only [hrun, bind_assoc, pure_bind, List.mapM_map]
  refine ((List.mapM_evalDistEq_map_mPi _ (targetList f I) (targetList_nodup f I)
    (mem_targetList f I)).bind_left _).trans ?_
  simp only [complete_some_map, udAdversary, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]
  exact EvalDistEq.rfl

/-- The preimage experiment is the hybrid whose selected fillers are real responses: hashes of
hidden uniform inputs. The adversary wins exactly when the forgery opens a filler. -/
private theorem preExperiment_evalDistEq_hybrid [DecidableEq T] :
    SM_DT_PRE_Experiment (preAdversary P enc K I A f) =ᵈ
      hybrid P enc K I A f fun pp =>
        Fintype.mPi fun n => SM_DT_UD_response .real (udProblem P I f) pp (tweak P n) := by
  have hrun (pp : PP) :
      (simulateQ (SM_DT_PRE_oracles (preProblem P I f) pp)
        (preAdversary P enc K I A f).choose).run ([], []) = (do
          let xs ← ((targetList f I).map (tweak P)).mapM
            fun _ => ($ᵗ Input f H v : ProbComp (Input f H v))
          let state ← complete f I (some (List.zipWith
            (fun t x => P.thf.eval pp t (embed P f x)) ((targetList f I).map (tweak P)) xs))
          pure (state, (((targetList f I).map (tweak P)).zip xs, []))) := by
    simp only [preAdversary, setup, simulateQ_bind, StateT.run_bind]
    rw [SM_DT_PRE_registerTargets_run_of_fresh _ (nodup_map_tweak_targetList P f I)
      (by simp [TweakFresh, TweakReserved])
      (by simp only [List.length_nil, zero_add, List.length_map, length_targetList]; exact le_rfl)]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
      SM_DT_PRE_oracles_run_liftComp, List.nil_append]
    rfl
  have hreal (pp : PP) :
      (fun n : Target f I => SM_DT_UD_response .real (udProblem P I f) pp (tweak P n)) =
        fun n => (fun x => P.thf.eval pp (tweak P n) (embed P f x)) <$>
          ($ᵗ Input f H v : ProbComp (Input f H v)) := by
    funext n
    simp only [SM_DT_UD_response, map_eq_bind_pure_comp]
    rfl
  unfold SM_DT_PRE_Experiment hybrid
  refine EvalDistEq.bind_right _ fun pp => ?_
  simp only [hrun, bind_assoc, pure_bind, List.mapM_map, Function.comp_def]
  refine ((List.mapM_evalDistEq_map_mPi _ (targetList f I) (targetList_nodup f I)
    (mem_targetList f I)).bind_left _).trans ?_
  rw [hreal, ← Fintype.mPi_map, bind_map_left, bind_map_left]
  refine EvalDistEq.bind_right _ fun x => ?_
  have hzip : List.zipWith (fun t x => P.thf.eval pp t (embed P f x))
      ((targetList f I).map (tweak P)) ((targetList f I).map x) =
        (targetList f I).map fun n => P.thf.eval pp (tweak P n) (embed P f (x n)) := by
    simp [List.zipWith_map]
  have hhist : ((targetList f I).map (tweak P)).zip ((targetList f I).map x) =
      (targetList f I).map fun n => (tweak P n, x n) :=
    List.zip_map'
  rw [hzip, hhist, complete_some_map, bind_map_left]
  refine EvalDistEq.bind_right _ fun other => ?_
  simp only [preAdversary, observe, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun out => ?_
  cases hx : extractFillerOpening P enc K I f pp _ out with
  | none =>
    simp only [openingEvent, hx, Option.isSome_none, bind_assoc, pure_bind]
    have hnone : ((targetList f I).map fun n => (tweak P n, x n))[targetCapacity f I]? = none := by
      simp
    simp only [hnone]
    exact EvalDistEq.bind_const _ _
  | some result =>
    obtain ⟨n, input⟩ := result
    have hpre := extractFillerOpening_sound P enc K I f pp _ out n input hx
    rw [assemble_selected] at hpre
    have hwin : decide ((preProblem P I f).th.eval pp (tweak P n) ((preProblem P I f).emb input) =
        (preProblem P I f).th.eval pp (tweak P n) ((preProblem P I f).emb (x n))) = true :=
      decide_eq_true hpre
    simp only [openingEvent, hx, Option.isSome_some, pure_bind, List.getElem?_map,
      getElem?_targetList_targetIndex, Option.map_some, hwin]
    exact EvalDistEq.rfl

/-- With ideal answers the hybrid is the unforgeability interaction of the interval scheme,
observed through `openingEvent` at the seed and the fillers of the secret key. -/
private theorem hybrid_ideal_evalDistEq_interaction :
    (hybrid P enc K I A f fun pp =>
        Fintype.mPi fun n => SM_DT_UD_response .ideal (udProblem P I f) pp (tweak P n)) =ᵈ
      (fun p => openingEvent P enc K I f p.1.complete.seed p.1.fillers p.2) <$>
        (intervalScheme P enc K I).interactionWithSecretKey A := by
  refine EvalDistEq.trans ?_ (map_interactionWithSecretKey_evalDistEq_view P enc K I A
    fun pp fillers out => openingEvent P enc K I f pp fillers out).symm
  refine EvalDistEq.bind_right _ fun pp => ?_
  have h : (do
      let selected ← (sampleTable f I : ProbComp (Target f I → H))
      let other ← sampleTable f.other I
      pure (assemble f I selected other)) =ᵈ sampleFillers I H :=
    let : MeasurableSpace H := ⊤
    EvalDistEq.of_evalDist_eq (evalDist_assemble_sampleTable f I)
  have h' := h.bind_left (observe P enc K I A f pp)
  simp only [bind_assoc, pure_bind] at h'
  exact h'

/-- A forgery against the interval scheme opens a filler of family `f`, at the seed and fillers of
the secret key, with probability at most the undetectability advantage of `udAdversary` plus the
preimage advantage of `preAdversary`. -/
theorem prEvent_openingEvent_le_advantages [DecidableEq T] :
    Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
        openingEvent P enc K I f p.1.complete.seed p.1.fillers p.2 = true] ≤
      SM_DT_UD_Advantage (udAdversary P enc K I A f) +
        SM_DT_PRE_Advantage (preAdversary P enc K I A f) := by
  have hideal := ((udExperiment_evalDistEq_hybrid P enc K I A f .ideal).trans
    (hybrid_ideal_evalDistEq_interaction P enc K I A f)).evalDist_eq (α := Bool)
  have hreal := ((udExperiment_evalDistEq_hybrid P enc K I A f .real).trans
    (preExperiment_evalDistEq_hybrid P enc K I A f).symm).evalDist_eq (α := Bool)
  have hle := MeasureTheory.Measure.apply_true_le_add_boolDist
    𝒟[SM_DT_UD_Experiment .ideal (udAdversary P enc K I A f)]
    𝒟[SM_DT_UD_Experiment .real (udAdversary P enc K I A f)]
  rw [← prEvent_map _ _ (· = true), prEvent_eq_evalDist_singleton, ← hideal]
  have hpre : 𝒟[SM_DT_UD_Experiment .real (udAdversary P enc K I A f)] {true} =
      SM_DT_PRE_Advantage (preAdversary P enc K I A f) := by
    rw [hreal]
    rfl
  rw [hpre, MeasureTheory.Measure.boolDist_comm, add_comm] at hle
  exact hle

section full

variable [DecidableEq T]

/-- On the full interval there is no target and no filler, and the undetectability advantage
is zero. -/
@[simp] theorem udAdvantage_full :
    SM_DT_UD_Advantage (udAdversary P enc K (no_index ⊤) A f) = 0 := by
  have h (world : SM_DT_UD_World) := (udExperiment_evalDistEq_hybrid P enc K ⊤ A f
    world).evalDist_eq (α := Bool)
  simp only [SM_DT_UD_Advantage, h, Fintype.mPi_of_isEmpty]
  exact MeasureTheory.Measure.boolDist_self _

/-- On the full interval the preimage advantage is zero. -/
@[simp] theorem preAdvantage_full :
    SM_DT_PRE_Advantage (preAdversary P enc K (no_index ⊤) A f) = 0 := by
  rw [SM_DT_PRE_Advantage, (preExperiment_evalDistEq_hybrid P enc K ⊤ A
    f).evalDist_eq (α := Bool), ← prEvent_eq_evalDist_singleton]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
  simp only [hybrid, observe, openingEvent_full, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hb
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hb
  simp

end full

end GXMSS.Interval.Filler
