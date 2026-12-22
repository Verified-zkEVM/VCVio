/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Asymptotics.ComputationalComplexity
public import VCVioFrontier.OracleComp.Realization
import PolyFun.Realizability.PolyRunClosure
import PolyFunFrontier.Realizability.MultiTape.Loop

/-!
# A family of coin flips on one machine

`flipParity n` flips `n` fair coins and returns their parity. The family has a polynomial run with
silent calls at the step class of multi-tape polynomial time, with the security parameter in unary
(`isPolyRealizableWithSilentOn_flipParity`), so `SecurityFamily.IsPolyRealizableWithSilentOn` is
satisfiable at a class of real machines by a family whose number of queries grows. Adequacy turns
the run into one strict PPT machine for every parameter (`flipParity_isPPTOn`).

The test fails if the packed interface, whose queries carry the parameter, stops admitting the call
and loop rules of PolyFun, or if the predicate on families stops matching the hypothesis of
`IsPolyRealizableWithSilentOn.isPPTOn_simulateQ`.
-/

public section

namespace VCVioFrontierTest.ComputationalComplexity

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation PFunctor.StepClass
open Cslib.Probability Turing.MultiTapeTM OracleComp OracleComp.SecurityFamily VCVioFrontier

/-- The parity of `parity` and `k` coin flips. -/
def parityFrom : ℕ → Bool → OracleComp coinSpec Bool
  | 0, parity => pure parity
  | k + 1, parity => do
    let flip ← coinSpec.query ()
    parityFrom k (xor parity flip)

/-- The parity of `n` coin flips. -/
def flipParity (n : ℕ) (_ : Unit) : OracleComp coinSpec Bool :=
  parityFrom n false

/-- The packed interface: one coin for each security parameter. -/
abbrev coins : OracleSpec ((_ : ℕ) × Unit) :=
  Spec fun _ : ℕ => coinSpec

/-- A fair coin at every security parameter. -/
noncomputable def fairCoins : QueryImpl coins _root_.ProbComp where
  toFun t := fairBits t.2

/-! ## Encodings -/

/-- The input is the security parameter, in unary. -/
def encInput : Input (fun _ => Unit) ↪ List Bool :=
  encOfEquiv (Equiv.sigmaUnique ℕ fun _ => Unit) encUnary

/-- The result is the security parameter and a bit. -/
def encOutput : Output (fun _ => Bool) ↪ List Bool :=
  encOfEquiv (Equiv.sigmaEquivProd ℕ Bool) (encPair encUnary encBool)

/-- An answer is the security parameter of its query and a bit. -/
def encAnswer : coins.toPFunctor.Idx ↪ List Bool :=
  encOfEquiv ⟨fun index => (index.1.1, index.2), fun pair => ⟨⟨pair.1, ()⟩, pair.2⟩,
    fun _ => rfl, fun _ => rfl⟩ (encPair encUnary encBool)

/-- The boundary of the packed family. -/
abbrev boundary : Boundary multiTapePolyTime coins.toPFunctor (Input fun _ => Unit)
    (Output fun _ => Bool) :=
  ⟨encInput, encOutput, encInput, encAnswer⟩

theorem computableInPolyTime_parameter :
    ComputableInPolyTime (fun input : Input fun _ => Unit => input.1) encInput encUnary :=
  (ComputableInPolyTime.id' (encIn := encInput)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_answer :
    ComputableInPolyTime (fun index : coins.toPFunctor.Idx => (index.1.1, (index.2 : Bool)))
      encAnswer (encPair encUnary encBool) :=
  (ComputableInPolyTime.id' (encIn := encAnswer)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_query :
    ComputableInPolyTime (fun index : coins.toPFunctor.Idx => index.1) encAnswer encInput :=
  ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_answer).of_enc_eq fun _ => rfl

theorem computableInPolyTime_flip :
    ComputableInPolyTime (fun index : coins.toPFunctor.Idx => (index.2 : Bool)) encAnswer encBool :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_answer

/-- The coins are strict PPT at the encodings of the boundary. -/
theorem fairCoins_isPPTOn : IsPPTOn boundary.pos boundary.idx fun position =>
    (fun answer => (⟨position, answer⟩ : coins.toPFunctor.Idx)) <$>
      fairCoins.toHandler position := by
  refine (isPPTOn_uniform_bool encInput).map_with ?_
  exact ((computableInPolyTime_parameter.comp (ComputableInPolyTime.fst encInput encBool)).prod
    (ComputableInPolyTime.snd encInput encBool)).of_enc_eq fun _ => rfl

/-! ## The run -/

/-- One flip at the parameter of the input, added to the parity so far. -/
def step (input : Input fun _ => Unit) (parity : Bool) : OracleComp coins Bool := do
  let flip ← coins.query input
  pure (xor parity flip)

/-- The packed family is a counted loop, followed by the tag of its result. -/
theorem packComp_parityFrom (n k : ℕ) (parity : Bool) :
    packComp (spec := fun _ => coinSpec) (β := fun _ => Bool) n (parityFrom k parity) =
      Nat.iterateM k (step ⟨n, ()⟩) parity >>= fun result => pure ⟨n, result⟩ := by
  induction k generalizing parity with
  | zero => rfl
  | succ k ih =>
    rw [Nat.iterateM_succ_bind]
    change ((coins.query ⟨n, ()⟩ : OracleComp coins Bool) >>= fun flip =>
      packComp (spec := fun _ => coinSpec) (β := fun _ => Bool) n
        (parityFrom k (xor parity flip))) = _
    simp only [ih, step, bind_assoc, pure_bind]

/-- The family has a polynomial run with silent calls, with the security parameter in unary. -/
theorem isPolyRealizableWithSilentOn_flipParity :
    SecurityFamily.IsPolyRealizableWithSilentOn multiTapePolyTime boundary.withSilent
      (fun n t answer => answer ∈ (Cslib.ProbComp.eval (fairCoins.toHandler ⟨n, t⟩)).support)
      (fun _ => Set.univ) flipParity := by
  let parityBoundary := boundary.withOut encBool
  let stepBoundary := parityBoundary.withInput (encPair encInput encBool)
  have hanswer : ComputableInPolyTime
      (fun x : (Input (fun _ => Unit) × Bool) × coins.toPFunctor.Idx => xor x.1.2 x.2.2)
      (encPair (encPair encInput encBool) encAnswer) encBool :=
    (ComputableInPolyTime.of_finite (fun pair : Bool × Bool => xor pair.1 pair.2)
      (encIn := encPair encBool encBool)).comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (computableInPolyTime_flip.comp (ComputableInPolyTime.snd _ _)))
  have hstep := (isPolyRealizableOn_call (bd := stepBoundary) (s := Set.univ)
    (allows := fun position answer =>
      answer ∈ (Cslib.ProbComp.eval (fairCoins.toHandler position)).support)
    (query := fun x => x.1) (answer := fun x => xor x.1.2 x.2.2)
    (ComputableInPolyTime.fst _ _) hanswer
    (Lens.isAdmissible_id_multiTapePolyTime _ computableInPolyTime_query)
    (PolyRun.exists_size_answer_le_of_isPPTOn stepBoundary _ fairCoins_isPPTOn
      (ComputableInPolyTime.fst _ _) hanswer)).withSilent computableInPolyTime_query
  have hloop := IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime (bd := parityBoundary)
    computableInPolyTime_query (step := step) (s := Set.univ) hstep
    computableInPolyTime_parameter (init := fun _ => false) (.const false)
    (fun _ _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => Set.mem_univ _)
    (fun _ _ _ _ _ _ => FreeM.wpFold_demonicUnder_of_forall _ (fun _ => trivial) _)
    ⟨fun _ => 1, isPolyBounded_const _ 1, fun _ _ parity _ _ _ => by
      change (encBool parity).length ≤ 1
      simp⟩
  have htag : ComputableInPolyTime
      (fun pair : Bool × Input (fun _ => Unit) => (⟨pair.2.1, pair.1⟩ : Output fun _ => Bool))
      (encPair encBool encInput) encOutput :=
    ((computableInPolyTime_parameter.comp (ComputableInPolyTime.snd _ _)).prod
      (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl
  refine ((hloop.bindWith (outRep := encOutput) (next := fun input parity => pure ⟨input.1, parity⟩)
    (isPolyRealizableWithSilentOn_ofFn htag)).mono fun _ _ => Set.mem_univ _).congr ?_
  exact fun input => (packComp_parityFrom input.1 input.1 false).symm

/-- One probabilistic machine with a polynomial clock flips the coins at every security parameter.
-/
theorem flipParity_isPPTOn :
    IsPPTOn encInput encOutput fun input => simulateQ fairCoins (packProgram flipParity input) :=
  IsPolyRealizableWithSilentOn.isPPTOn_simulateQ (bd := boundary) fairCoins fairCoins_isPPTOn
    (isPolyRealizableWithSilentOn_flipParity.mono fun _ _ => Set.mem_univ _)

end VCVioFrontierTest.ComputationalComplexity
