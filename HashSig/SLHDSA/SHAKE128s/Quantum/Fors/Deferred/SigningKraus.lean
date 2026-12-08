/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedReference
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport

/-!
# The compiled signing port over the compressed oracle

The signing port of the compiled coverage program reads the message digest at the memoized
address with one basis read (`coverageSign`). Run on the compressed oracle, each of its outcome
branches is conjugation by the signing Kraus operator of the projected reference
(`signKraus`), so the compressed run of the port is the reference's signing read (`signStep`).

* `signReadBlock`: the database block of a digest branch of the signing read; the reference's
  digest-branch Kraus operator is the identity on the unit port register beside it
  (`signBranchKraus_eq_one_kronecker`).
* `branch_run₂_coverageSign_compressedRuntime_apply`: with any held register, a branch of the
  compressed run sums the conjugations by the identity on the held register beside the database
  blocks of the digest branches reporting that result.

## Main statements

* `coverageSign_branch_compressed_eq_signKraus`: on the unit port register, a branch of the
  compressed run of `coverageSign` is conjugation by `signKraus`; equivalently
  `run₂_coverageSign_compressedRuntime_eq_signStep`.
* `run₂_coveragePort_inr_compressedRuntime`: the compressed run of the compiled signing port,
  with its exposure of the port register and an arbitrary spectator, is the call of any runtime over
  the compressed database whose signing branches are conjugations by `signKraus`, e.g.
  `projectedSteps` and `stockSteps`; `run₂_coveragePort_inr_compressedRuntime_of_eq` takes the
  signing step as `signStep` instead.
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.ForsCoverage
open scoped Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

variable (D : Finset Bytes)

/-! ## The database block of a digest branch -/

/-- The database block of a digest branch of the signing read: the basis-read block at the
memoized message-digest input inside the base domain; otherwise the identity on the first branch
and zero on the others. -/
@[expose]
noncomputable def signReadBlock (pk : PublicKey) (memo : Bytes → Digest) (request : Message)
    (y : DigestBits) : Matrix (Database D DigestBits) (Database D DigestBits) ℂ :=
  match request.frame with
  | none => if y = 0 then 1 else 0
  | some frame =>
    if h : Hashing.messageInput (memo frame) pk frame ∈ D then
      compressedBasisReadBlock ⟨_, h⟩ y
    else if y = 0 then 1 else 0

/-- Inside the base domain the database block of a digest branch is the basis-read block at the
memoized message-digest input. -/
theorem signReadBlock_of_mem (pk : PublicKey) (memo : Bytes → Digest) (request : Message)
    {frame : Bytes} (valid : request.frame = some frame)
    (mem : Hashing.messageInput (memo frame) pk frame ∈ D) (y : DigestBits) :
    signReadBlock D pk memo request y = compressedBasisReadBlock ⟨_, mem⟩ y := by
  simp only [signReadBlock, valid, mem, ↓reduceDIte]

/-- The digest-branch Kraus operator of the reference is the identity on the unit port register
beside the database block of the branch. -/
theorem signBranchKraus_eq_one_kronecker (pk : PublicKey) (memo : Bytes → Digest)
    (request : Message) (y : DigestBits) :
    signBranchKraus D pk memo request y =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ signReadBlock D pk memo request y := by
  have scalar : (if y = 0 then (1 : Matrix (Unit × Database D DigestBits)
      (Unit × Database D DigestBits) ℂ) else 0) =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ (if y = 0 then 1 else 0) := by
    split_ifs
    · exact one_kronecker_one.symm
    · exact (kronecker_zero _).symm
  unfold signBranchKraus signReadBlock
  rcases request.frame with _ | frame
  · exact scalar
  · dsimp only
    by_cases h : Hashing.messageInput (memo frame) pk frame ∈ D
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact scalar

/-! ## The compressed run with any held register -/

/-- A branch of a pure step applied to a state: the state at its value, zero elsewhere. -/
private theorem branch_pure_apply_eq_ite {A : Type} [Fintype A] {α : Type} [DecidableEq α]
    (v r : α) (σ : Matrix A A ℂ) :
    (SubInstrument.pure v : SubInstrument A A α).branch r σ = if v = r then σ else 0 := by
  split_ifs with h
  · subst h
    rw [SubInstrument.branch_pure_self, LinearMap.id_apply]
  · rw [SubInstrument.branch_pure_of_ne (Ne.symm h), LinearMap.zero_apply]

/-- When every digest branch reports the same result `v`, the scalar blocks applied to a state sum
to the state at `v` and to zero elsewhere. -/
private theorem sum_ite_scalar_apply (W : QReg) (v r : SigningResult)
    (σ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ) :
    (∑ y : DigestBits, if v = r then MatrixMap.conj ((1 : Matrix W W ℂ) ⊗ₖ
      (if y = 0 then (1 : Matrix (Database D DigestBits) (Database D DigestBits) ℂ) else 0)) σ
      else 0) = if v = r then σ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (0 : DigestBits) (fun y _ hy => by
        rw [ite_eq_right hy, kronecker_zero, MatrixMap.conj_zero, LinearMap.zero_apply])
        (by simp), ite_eq_left rfl, one_kronecker_one, MatrixMap.conj_one, LinearMap.id_apply]
  · exact Finset.sum_const_zero

/-- **Compressed signing read with a held register.** A branch of the compressed run of the
signing port, holding the register `W`, sends a state to the sum, over the digest branches
reporting that result, of its conjugations by the identity on `W` beside the database block of the
branch. -/
theorem branch_run₂_coverageSign_compressedRuntime_apply (W : QReg) (setup : Setup)
    (memo : Bytes → Digest) (request : Message) (r : SigningResult)
    (σ : Matrix (W × Database D DigestBits) (W × Database D DigestBits) ℂ) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D W setup memo request)).branch r σ =
      ∑ y, if signBranch D setup memo request y = r then
        MatrixMap.conj ((1 : Matrix W W ℂ) ⊗ₖ signReadBlock D setup.pk memo request y) σ
      else 0 := by
  classical
  unfold coverageSign signBranch signReadBlock
  rcases request.frame with _ | frame
  · dsimp only
    rw [QuantumRuntime.run₂_pure, branch_pure_apply_eq_ite, sum_ite_scalar_apply]
  · dsimp only
    unfold coverageRead
    by_cases hD : Hashing.messageInput (memo frame) setup.pk frame ∈ D
    · simp only [dite_eq_left hD, QuantumRuntime.run₂_bind, QuantumRuntime.run₂_pure,
        SubInstrument.bind, DSubInstrument.branch_bind_apply]
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [branch_compressedBasisRead_eq_conj]
      erw [branch_pure_apply_eq_ite]
      simp only [signDraw, signOut, hD, ↓reduceIte]
    · simp only [hD, ↓reduceDIte, ↓reduceIte, QuantumRuntime.run₂_pure,
        branch_pure_apply_eq_ite, signDraw, signOut]
      exact (sum_ite_scalar_apply D W _ r σ).symm

/-- **The compressed signing port is the reference's signing read.** On the unit port register,
each branch of the compressed run of the signing port is conjugation by the reference's signing
Kraus operator of that result. -/
theorem coverageSign_branch_compressed_eq_signKraus (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (r : SigningResult) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D (QReg.of Unit) setup memo request)).branch r =
      MatrixMap.conj (signKraus D setup memo request r) := by
  refine LinearMap.ext fun σ => ?_
  rw [branch_run₂_coverageSign_compressedRuntime_apply, conj_signKraus_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [signBranchKraus_eq_one_kronecker]

/-- The compressed run of the signing port on the unit port register is the signing read of the
projected reference. -/
theorem run₂_coverageSign_compressedRuntime_eq_signStep (setup : Setup) (memo : Bytes → Digest)
    (request : Message) :
    (compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D (QReg.of Unit) setup memo request) = signStep D setup memo request :=
  DSubInstrument.ext <| funext fun r => by
    rw [coverageSign_branch_compressed_eq_signKraus, branch_signStep]

/-! ## The compiled signing port -/

/-- Holding the port register beside a spectator `E` and acting on the database by `S` agrees with
exposing the unit port register, acting by `S` beside it, and carrying `E` along: the two
regroupings of the registers differ only by relabellings. -/
private theorem conj_one_kronecker_frame_relabel {A E : QReg} {T : Type} [Fintype T]
    [DecidableEq T] (e : A ≃ Unit × E) (S : Matrix T T ℂ) (ρ : Matrix (A × T) (A × T) ℂ) :
    MatrixMap.conj ((1 : Matrix (Unit × E) (Unit × E) ℂ) ⊗ₖ S)
      (((SubInstrument.relabel e).frame T).branch () ρ) =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit T E)).branch ()
        ((MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ S)).amplify E
          ((SubInstrument.relabel (QuantumRuntime.queryEquivIn e T)).branch () ρ)) := by
  rw [SubInstrument.frame_relabel, MatrixMap.amplify_conj]
  simp only [SubInstrument.relabel_branch_apply]
  ext ⟨⟨u, x⟩, d⟩ ⟨⟨u', x'⟩, d'⟩
  simp [MatrixMap.conj_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    QuantumRuntime.queryEquivIn, QuantumRuntime.queryEquivOut, apply_ite (starRingEnd ℂ)]

/-- Amplifying the conjugation by a signing Kraus operator sums the amplified conjugations by the
digest-branch Kraus operators reporting its result. -/
private theorem amplify_conj_signKraus_apply (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (r : SigningResult) (E : QReg)
    (τ : Matrix ((Unit × Database D DigestBits) × E) ((Unit × Database D DigestBits) × E) ℂ) :
    (MatrixMap.conj (signKraus D setup memo request r)).amplify E τ =
      ∑ y, if signBranch D setup memo request y = r then
        (MatrixMap.conj (signBranchKraus D setup.pk memo request y)).amplify E τ else 0 := by
  ext b b'
  rw [MatrixMap.amplify_apply, conj_signKraus_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [MatrixMap.amplify_apply]
  · rfl

variable {B : ℕ} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)

/-- The compiled signing port exposes the port register and then runs the signing read holding
the port register beside the spectator. -/
private theorem branch_run₂_coveragePort_inr (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (E : QReg) {A : QReg} (e : A ≃ Unit × E) (served : List HashOutput)
    (r : SigningResult) (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inr request) E e served)).branch r ρ =
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D (QReg.of (Unit × E)) setup memo request)).branch r
      (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch () ρ) := by
  change ((compressedRuntime D DigestBits).run₂ .instruments
    ((QComp.act (B := QReg.of (Unit × E)) (SubInstrument.relabel e)).bind
      fun _ => coverageSign D (QReg.of (Unit × E)) setup memo request)).branch r ρ = _
  rw [QuantumRuntime.run₂_act_bind, DSubInstrument.branch_bind_unit]
  rfl

/-- **The compiled signing port over the compressed oracle.** Run on the compressed oracle, the
signing port of the compiled coverage program, with its exposure of the port register and any
spectator, is the call of any runtime over the compressed database whose signing branches are
conjugations by the reference's signing Kraus operators `signKraus`, as for the projected reference
(`projectedSteps_kraus`) and every stock runtime (`stockSteps_branch`). -/
theorem run₂_coveragePort_inr_compressedRuntime (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (E : QReg) {A : QReg}
    (e : A ≃ Unit × E) (served : List HashOutput)
    (init : SubState (QReg.of (Database D DigestBits)))
    (steps : (i : (referenceSpec (QuantumGame.Address B)).Port) →
      SubInstrument ((referenceSpec (QuantumGame.Address B)).In i × Database D DigestBits)
        ((referenceSpec (QuantumGame.Address B)).Out i × Database D DigestBits)
        ((referenceSpec (QuantumGame.Address B)).Result i))
    (signing : ∀ r, (steps (.inr request)).branch r =
      MatrixMap.conj (signKraus D setup memo request r)) :
    (compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup memo (.inr request) E e served) =
      (QuantumRuntime.mk (QReg.of (Database D DigestBits)) init steps).queryStep
        (.inr request) E e := by
  refine DSubInstrument.ext (funext fun r => LinearMap.ext fun ρ => ?_)
  have branch := signing r
  have port := branch_run₂_coveragePort_inr D inside setup memo request E e served r ρ
  have read := branch_run₂_coverageSign_compressedRuntime_apply D (QReg.of (Unit × E)) setup memo
    request r (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch () ρ)
  have amplified := amplify_conj_signKraus_apply D setup memo request r E
    ((SubInstrument.relabel (QuantumRuntime.queryEquivIn e (Database D DigestBits))).branch () ρ)
  have call := QuantumRuntime.queryStep_branch_apply
    (R := QuantumRuntime.mk (QReg.of (Database D DigestBits)) init steps) (.inr request) E e r ρ
  refine port.trans (read.trans (Eq.trans ?_ call.symm))
  change _ = (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit (Database D DigestBits)
    E)).branch () (((steps (.inr request)).branch r).amplify E
      ((SubInstrument.relabel (QuantumRuntime.queryEquivIn e (Database D DigestBits))).branch ()
        ρ))
  rw [branch]
  refine Eq.trans ?_ (congrArg (fun τ => (SubInstrument.relabel
    (QuantumRuntime.queryEquivOut Unit (Database D DigestBits) E)).branch () τ) amplified).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [signBranchKraus_eq_one_kronecker]
    exact conj_one_kronecker_frame_relabel e _ ρ
  · rw [map_zero]

/-- The compiled signing port over the compressed oracle is the signing call of any runtime over
the compressed database whose signing step is the reference's signing read `signStep`, such as the
projected reference (`projectedSteps_inr`) and every stock runtime (`stockSteps_inr`). -/
theorem run₂_coveragePort_inr_compressedRuntime_of_eq (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (E : QReg) {A : QReg}
    (e : A ≃ Unit × E) (served : List HashOutput)
    (init : SubState (QReg.of (Database D DigestBits)))
    (steps : (i : (referenceSpec (QuantumGame.Address B)).Port) →
      SubInstrument ((referenceSpec (QuantumGame.Address B)).In i × Database D DigestBits)
        ((referenceSpec (QuantumGame.Address B)).Out i × Database D DigestBits)
        ((referenceSpec (QuantumGame.Address B)).Result i))
    (signing : steps (.inr request) = signStep D setup memo request) :
    (compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup memo (.inr request) E e served) =
      (QuantumRuntime.mk (QReg.of (Database D DigestBits)) init steps).queryStep
        (.inr request) E e :=
  run₂_coveragePort_inr_compressedRuntime D inside setup memo request E e served init steps
    fun r => (congrArg (fun s => DSubInstrument.branch s r) signing).trans
      (branch_signStep D setup memo request r)

end SLHDSA.SHAKE128s.CanonicalOverlay
