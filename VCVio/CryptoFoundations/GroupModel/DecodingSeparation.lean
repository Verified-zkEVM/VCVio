/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.GroupModel.Encoding
public import VCVio.CryptoFoundations.GroupModel.Tracking
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
import VCVio.CryptoFoundations.GroupModel.Projection
import VCVio.CryptoFoundations.GroupModel.ToExplained
import Mathlib.Algebra.Module.Torsion.Free

/-! # Handle adversaries without decoding reduce to discrete logarithms

This is S2 of Section 7 of the group-models design note, algebraic against standard without
decoding. For a fixed `g` the game `recoveryExperiment` samples `x` uniformly from `F`, sets
`Y := x • g`, and runs a handle adversary in the real model from the table `[g]` on the string
`enc Y`, with the encoding oracle, uniform coins and the decoding oracle `decImpl`. The adversary
wins when its output handle reads `Y`.

A handle adversary without decoding that wins hands a discrete-logarithm solver its answer:
`recoveryReduction` runs it in the tracking model on the table for `[g]` and reads the coefficient
`c` of the returned handle. The handle denotes `c • g`, and `c • g = x • g` exactly when
`c = x`, because `g ≠ 0` and `F` is a field. So for `g ≠ 0` the game played by the adversary,
granted the decoding oracle (`RecoveryAdversary.toDecoding`, by `liftComp`), is the
discrete-logarithm experiment of the named reduction (`recoveryExperiment_toDecoding`), and the
success probabilities are equal (`prEvent_recoveryExperiment_toDecoding`). Nothing is assumed of
`enc` or `dec`. The challenge distribution is part of the statement. The design note remarks that
were `Y` uniform in a `G` larger than `F • g`, a handle adversary could not reach a `Y` outside
`F • g`, and the equality would fail. No theorem here states that case.

The two trivial attacks need the encoding to carry the element. With a decoding oracle such that
`∀ x : F, dec (enc (x • g)) = some (x • g)`, one decoding query wins
(`recoveryExperiment_recoveryDecodingAttack_eq_one`). In the element-level game
`elementRecoveryExperiment`, a standard adversary returns `(dec (enc Y)).getD 0` and wins under
the same hypothesis on `dec` (`elementRecoveryExperiment_elementRecoveryAttack_eq_one`). When
`enc` is injective on `F • g`, the decoding `inverseDecoding`, which inverts `enc` on `F • g` by
choice, meets that hypothesis, and the standard adversary with it wins
(`elementRecoveryExperiment_elementRecoveryAttack_eq_one_of_injOn`).

The statement is not an unconditional bound, and it does not separate the classes as defined:
when the encoding carries the element, an algebraic adversary can search for the logarithm of `Y`
away from the group and build the handle with one `smul`. A separation needs a bound on that
computation, which this model does not express. This is the kind of example by which Katz, Zhang
and Zhou, and Zhandry, compare the models: the encoding carries information.

## References

* J. Katz, C. Zhang, H.-S. Zhou, *An Analysis of the Algebraic Group Model*, ePrint 2022/210.
* M. Zhandry, *To Label, or Not To Label (in Generic Groups)*, ePrint 2022/226.
* H. Lipmaa, R. Parisella, J. Siim, *Algebraic Group Model with Oblivious Sampling*,
  ePrint 2023/1504.
-/

public section

open OracleComp OracleSpec DiffieHellman

namespace GroupModel

variable {F G E : Type}

/-- A handle adversary without decoding on an encoded challenge: from a string it computes a
handle with group operations, the encoding oracle and uniform coins. -/
abbrev RecoveryAdversary (F E : Type) :=
  E → OracleComp (spec F groupSig + (encSpec (fun _ : Unit => E) + unifSpec)) Handle

/-- A handle adversary with decoding on an encoded challenge: from a string it computes a handle
with group operations, the encoding oracle, uniform coins and the decoding oracle. -/
abbrev DecodingRecoveryAdversary (F E : Type) :=
  E → OracleComp (spec F groupSig +
    (encSpec (fun _ : Unit => E) + (unifSpec + decSpec (fun _ : Unit => E)))) Handle

/-- The S2 game. It samples `x` uniformly, sets `Y := x • g`, and runs the adversary on `enc Y` in
the real model `Model.group G` from the table `[g]`, where handle `0` reads `g`, with the real
encoding oracle, uniform coins and the real decoding oracle. It returns whether the output handle
reads `Y`. -/
@[expose] def recoveryExperiment [CommSemiring F] [SampleableType F] [AddCommMonoid G]
    [Module F G] [DecidableEq G] (g : G) (enc : G → E) (dec : E → Option G)
    (A : DecodingRecoveryAdversary F E) : ProbComp Bool := do
  let x ← $ᵗ F
  let z ← run (Model.group G) (fun _ => id)
    (encImpl (m := ProbComp) (fun _ : Unit => enc) +
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Tbl fun _ : Unit => G) ProbComp) +
        decImpl (m := ProbComp) (fun _ : Unit => dec)))
    (A (enc (x • g))) (fun _ => [g])
  return decide (lookup z.2 () z.1 = x • g)

variable (F) in
/-- The element-level game beside S2. It samples `x` uniformly, sets `Y := x • g`, runs a
standard adversary on `enc Y`, and returns whether its output is `Y`. -/
@[expose] def elementRecoveryExperiment [SampleableType F] [SMul F G] [DecidableEq G] (g : G)
    (enc : G → E) (A : E → ProbComp G) : ProbComp Bool := do
  let x ← $ᵗ F
  let y ← A (enc (x • g))
  return decide (y = x • g)

/-- The S2 reduction to discrete logarithms. On `(g, X)` it runs the adversary on `enc X` in the
tracking model from the table `[g]`, whose entry at handle `0` is the basis element `g`, with the
encoding of each entry's element and uniform coins. It returns the coefficient at handle `0` of
the representation of the output handle. -/
@[expose] def recoveryReduction [CommSemiring F] [AddCommMonoid G] [Module F G] [DecidableEq G]
    (enc : G → E) (A : RecoveryAdversary F E) : DLogAdversary F G := fun g X =>
  (fun z => (lookup z.2 () z.1).1 0) <$>
    run (tracking.group (Model.group G)) (fun _ => Prod.snd)
      (encImpl (m := ProbComp) (fun (_ : Unit) (v : Coeffs F × G) => enc v.2) +
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (Tbl fun _ : Unit => Coeffs F × G) ProbComp))
      (A (enc X)) (trackInputs (F := F) fun _ : Unit => [g])

/-- Grant a handle adversary without decoding the decoding oracle, which it does not use. -/
@[expose] def RecoveryAdversary.toDecoding (A : RecoveryAdversary F E) :
    DecodingRecoveryAdversary F E :=
  fun e => liftComp (A e) _

/-- The trivial attack with decoding: one decoding query of the input string. It returns the
handle it gets, or handle `0` when the string decodes to nothing. -/
@[expose] def recoveryDecodingAttack (F E : Type) : DecodingRecoveryAdversary F E := fun e => do
  let h ← (spec F groupSig + (encSpec (fun _ : Unit => E) +
    (unifSpec + decSpec (fun _ : Unit => E)))).query (.inr (.inr (.inr ⟨(), e⟩)))
  pure (h.getD 0)

/-- The trivial standard attack: decode the input string, or return `0` when it decodes to
nothing. -/
@[expose] def elementRecoveryAttack [Zero G] (dec : E → Option G) : E → ProbComp G :=
  fun e => pure ((dec e).getD 0)

variable (F) in
open Classical in
/-- The decoding that inverts `enc` on `F • g` by choice: a string that is the encoding of some
`x • g` decodes to such a multiple, and every other string decodes to nothing. -/
noncomputable def inverseDecoding [SMul F G] (g : G) (enc : G → E) : E → Option G :=
  fun e => if h : ∃ x : F, enc (x • g) = e then some (h.choose • g) else none

section Reduction

variable [CommSemiring F] [AddCommMonoid G] [Module F G] [DecidableEq G]

/-- In every reachable table of the tracking run from `[g]`, a handle reads the multiple of `g`
by the coefficient of its representation at handle `0`. -/
private theorem lookup_eq_smul_of_mem_support (enc : G → E) (g : G) {α : Type}
    (oa : OracleComp (spec F groupSig + (encSpec (fun _ : Unit => E) + unifSpec)) α)
    (z : α × Tbl fun _ : Unit => Coeffs F × G)
    (hz : z ∈ support (run (tracking.group (Model.group G)) (fun _ => Prod.snd)
      (encImpl (m := ProbComp) (fun (_ : Unit) (v : Coeffs F × G) => enc v.2) +
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (Tbl fun _ : Unit => Coeffs F × G) ProbComp)) oa
      (trackInputs (F := F) fun _ : Unit => [g]))) (h : Handle) :
    (lookup z.2 () h).2 = (lookup z.2 () h).1 0 • g := by
  have hpres : QueryImpl.PreservesInv
      (impl (tracking.group (Model.group G)) (fun _ => Prod.snd) ProbComp +
        (encImpl (m := ProbComp) (fun (_ : Unit) (v : Coeffs F × G) => enc v.2) +
          (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (Tbl fun _ : Unit => Coeffs F × G) ProbComp)))
      (Explains (F := F) (G := fun _ : Unit => G) fun _ => List.range 1) :=
    (impl_tracking_preservesInv (G := fun _ : Unit => G) _).add
      ((encImpl_tracking_preservesInv _ _).add fun _ => StateT.preservesInv_monadLift _ _)
  have hinv : Explains (fun _ => List.range 1) z.2 :=
    simulateQ_run_preservesInv _ _ hpres oa _ (explains_trackInputs fun _ : Unit => [g]) z hz
  have hext : Tbl.Extends (trackInputs (F := F) fun _ : Unit => [g]) z.2 := by
    refine run_extends _ _ _ ?_ oa _ z hz
    rintro (q | n) tbl w hw
    · rw [QueryImpl.add_apply_inl, encImpl_apply] at hw
      obtain rfl := (mem_support_pure_iff _ _).mp hw
      exact Tbl.Extends.refl tbl
    · obtain ⟨y, rfl⟩ : ∃ y, (y, tbl) = w := by simpa using hw
      exact Tbl.Extends.refl tbl
  have h0 : (lookup z.2 () 0).2 = g := by
    rw [lookup_eq_of_prefix () (hext ()) 0 (by simp [trackInputs])]
    rfl
  rw [hinv.lookup_eq_sum_given () h]
  simp [h0]

end Reduction

/-- **S2.** For `g ≠ 0`, the S2 game played by a handle adversary without decoding, granted the
decoding oracle that it does not use, is the discrete-logarithm experiment of
`recoveryReduction enc A`. Nothing is assumed of `enc` or `dec`. -/
theorem recoveryExperiment_toDecoding [Field F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (g : G) (hg : g ≠ 0) (enc : G → E)
    (dec : E → Option G) (A : RecoveryAdversary F E) :
    recoveryExperiment g enc dec A.toDecoding =
      dlogExperiment g (recoveryReduction enc A) := by
  have hrun (x : F) : run (Model.group G) (fun _ => id)
      (encImpl (m := ProbComp) (fun _ : Unit => enc) +
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Tbl fun _ : Unit => G) ProbComp))
      (A (enc (x • g))) (fun _ => [g]) =
        Prod.map id (mapTbl fun _ => Prod.snd) <$>
          run (tracking.group (Model.group G)) (fun _ => Prod.snd)
            (encImpl (m := ProbComp) (fun (_ : Unit) (v : Coeffs F × G) => enc v.2) +
              (QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (Tbl fun _ : Unit => Coeffs F × G) ProbComp))
            (A (enc (x • g))) (trackInputs (F := F) fun _ : Unit => [g]) := by
    have h := run_encImpl_tracking_map_snd (Model.group G) (fun _ => enc)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (Tbl fun _ : Unit => Coeffs F × G) ProbComp))
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Tbl fun _ : Unit => G) ProbComp))
      (fun _ _ => by simp) (A (enc (x • g))) (trackInputs (F := F) fun _ : Unit => [g])
    rw [initial_projection] at h
    exact h.symm
  unfold recoveryExperiment RecoveryAdversary.toDecoding dlogExperiment recoveryReduction
  simp only [run_liftComp, hrun, bind_map_left]
  refine bind_congr fun x => bind_congr_of_forall_mem_support _ fun z hz => ?_
  simp only [Prod.map_snd, Prod.map_fst, id_eq, lookup_snd,
    lookup_eq_smul_of_mem_support enc g _ z hz, (smul_left_injective F hg).eq_iff]

/-- **S2**, success probabilities. For `g ≠ 0`, a handle adversary without decoding wins the S2
game with the discrete-logarithm success probability of `recoveryReduction enc A`. -/
theorem prEvent_recoveryExperiment_toDecoding [Field F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (g : G) (hg : g ≠ 0) (enc : G → E)
    (dec : E → Option G) (A : RecoveryAdversary F E) :
    Pr{let b ← recoveryExperiment g enc dec A.toDecoding}[b = true] =
      Pr{let b ← dlogExperiment g (recoveryReduction enc A)}[b = true] := by
  rw [recoveryExperiment_toDecoding g hg]

/-- When decoding inverts the encoding on `F • g`, the decoding attack wins the S2 game with
probability `1`. -/
theorem recoveryExperiment_recoveryDecodingAttack_eq_one [CommSemiring F] [SampleableType F]
    [AddCommMonoid G] [Module F G] [DecidableEq G] (g : G) (enc : G → E) (dec : E → Option G)
    (hdec : ∀ x : F, dec (enc (x • g)) = some (x • g)) :
    Pr{let b ← recoveryExperiment g enc dec (recoveryDecodingAttack F E)}[b = true] = 1 := by
  have hrun (x : F) : run (Model.group G) (fun _ => id)
      (encImpl (m := ProbComp) (fun _ : Unit => enc) +
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Tbl fun _ : Unit => G) ProbComp) +
          decImpl (m := ProbComp) (fun _ : Unit => dec)))
      (recoveryDecodingAttack F E (enc (x • g))) (fun _ => [g]) =
        pure (1, append (fun _ : Unit => [g]) () (x • g)) := by
    simp only [recoveryDecodingAttack, run, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
      QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_pure]
    erw [decImpl_apply, hdec]
    rfl
  simp only [recoveryExperiment, hrun, pure_bind]
  simp [lookup, append]

/-- When `dec` inverts `enc` on `F • g`, the standard attack with `dec` wins the element-level
game with probability `1`. -/
theorem elementRecoveryExperiment_elementRecoveryAttack_eq_one [SampleableType F]
    [Zero G] [SMul F G] [DecidableEq G] (g : G) (enc : G → E) (dec : E → Option G)
    (hdec : ∀ x : F, dec (enc (x • g)) = some (x • g)) :
    Pr{let b ← elementRecoveryExperiment F g enc (elementRecoveryAttack dec)}[b = true] = 1 := by
  simp [elementRecoveryExperiment, elementRecoveryAttack, hdec]

/-- When `enc` is injective on `F • g`, the standard attack with `inverseDecoding F g enc` wins
the element-level game with probability `1`. -/
theorem elementRecoveryExperiment_elementRecoveryAttack_eq_one_of_injOn [SampleableType F]
    [Zero G] [SMul F G] [DecidableEq G] (g : G) (enc : G → E)
    (henc : Set.InjOn enc (Set.range fun x : F => x • g)) :
    Pr{let b ← (elementRecoveryExperiment F g enc
      (elementRecoveryAttack (inverseDecoding F g enc)))}[b = true] = 1 := by
  refine elementRecoveryExperiment_elementRecoveryAttack_eq_one g enc _ fun x => ?_
  have h : ∃ y : F, enc (y • g) = enc (x • g) := ⟨x, rfl⟩
  simp only [inverseDecoding, dite_eq_left h]
  exact congrArg some (henc ⟨_, rfl⟩ ⟨x, rfl⟩ h.choose_spec)

end GroupModel
