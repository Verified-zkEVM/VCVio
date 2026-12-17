/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.HiddenError
public import VCVio.Quantum.Foundations.Continuation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Terminal experiments on parallel SHAKE-128s graph overlays

Both executions keep the same deferred signing service, digest history
and log. Direct batches use either the full canonical graph or the
projected graph of currently available answers. A common terminal test
may examine the retained workspace and the entire compressed database.
-/

public section
open Quantum IPFunctor Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.L2Operator
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage AdditiveOracle.Parallel

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- Deferred nonce averaging preserves a comparison in square-root mass. -/
theorem nonce_root_le (S : Finset Bytes) (c : NonceCache) (frame : Option Bytes)
    {f g u : NonceCache → ℝ≥0∞}
    (b : ∀ c', f c' ^ (2⁻¹ : ℝ) ≤ g c' ^ (2⁻¹ : ℝ) + u c' ^ (2⁻¹ : ℝ)) :
    withSigningNonce S c frame f ^ (2⁻¹ : ℝ) ≤
      withSigningNonce S c frame g ^ (2⁻¹ : ℝ) + withSigningNonce S c frame u ^ (2⁻¹ : ℝ) := by
  classical
  cases frame with
  | none => exact b c
  | some x =>
    simp only [withSigningNonce, expectMass]
    split_ifs
    · exact rpow_inv_two_tsum_mul_le_of_le_add _ _ _ _ fun v => b (Function.update c x (some v))
    · exact b c

/-- Direct-call semantics of the two graph experiments. -/
inductive GraphView where
  /-- All canonical graph outputs are installed. -/
  | canonical
  /-- Each call projects the database and uses the currently open rows. -/
  | projected

/-- A terminal mass may depend on the submitted forgery and private signing history. -/
abbrev Terminal (D : Finset Bytes) :=
  ∀ A : QReg, Game.Forgery → NonceCache → List HashOutput → Game.SigningLog →
    Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ → ℝ≥0∞

/-- The terminal experiment as a function of an arbitrary incoming operator. -/
@[expose] noncomputable def graphRun (S : Finset Bytes) (view : GraphView) (test : Terminal D)
    (p : Program B A) :
    NonceCache → List HashOutput → Game.SigningLog → Matrix (A × DB) (A × DB) ℂ → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => NonceCache → List HashOutput → Game.SigningLog →
      Matrix (U × DB) (U × DB) ℂ → ℝ≥0∞)
    test
    (fun _ cmd next => match cmd with
      | .prim o => fun c h log ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame DB
          ∑' z, next (.up z) c h log (op.branch z ρ)
      | .query (.inl k) E e => fun c h log ρ =>
          let input := ((SubInstrument.relabel e).frame DB).branch () ρ
          let K := match view with
            | .canonical => fullOp inside setup k E
            | .projected => projectedOp inside setup h k E
          next (.up ()) c h log (MatrixMap.conj K input)
      | .query (.inr m) E e => fun c h log ρ =>
          withSigningNonce S c m.frame fun c' =>
            let op := (compressedRuntime D DigestBits).run₂ .instruments
              (coveragePort D inside setup c'.installed (.inr m) E e h)
            ∑' z : SigningResult, next (.up z.2) c' (referenceLedger Addr (.inr m) z h)
              (log ++ [⟨m, z.2⟩]) (op.branch z ρ)) p

private theorem nonce_comparison {U : Type} [Fintype U]
    (S : Finset Bytes) (c : NonceCache) (frame : Option Bytes)
    {f : NonceCache → Matrix U U ℂ → ℝ≥0∞} (hf : ∀ c', RootComparison (f c')) :
    RootComparison (fun σ => withSigningNonce S c frame fun c' => f c' σ) := by
  intro X Y _ _ Φ cp tni ρ hp K L
  have b := nonce_root_le S c frame fun c' => hf c' _ _ Φ cp tni hp K L
  rwa [withSigningNonce_const] at b

private theorem full_tni (k : ℕ) (E : QReg) :
    (MatrixMap.conj (fullOp inside setup k E)).IsTNI := by
  classical
  intro ρ hp
  refine (MatrixMap.re_trace_conj_le _ hp).trans (mul_le_of_le_one_left hp.trace_re_nonneg ?_)
  exact pow_le_one₀ (norm_nonneg _) (norm_routedKraus_le _ _ _ _)

variable (S : Finset Bytes) (test : Terminal D)
    (valid : ∀ U y c h log, RootComparison (test U y c h log))

include valid in
/-- Every suffix in the full graph run is a valid continuation for comparing the
preceding batch. This includes suffixes with adaptive signing requests. -/
theorem graphRun_comparison (p : Program B A) (c : NonceCache) (h : List HashOutput)
    (log : Game.SigningLog) :
    RootComparison (graphRun inside setup S .canonical test p c h log) := by
  induction p using QuantumComp.inductionOn generalizing c h log with
  | pure A y => exact valid A y c h log
  | primBind A o next ih =>
    exact RootComparison.instrument ((LocalSig.Interp.instruments o.val).frame DB)
      (fun z => ih z c h log)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let pre := (SubInstrument.relabel e).frame DB
      exact RootComparison.comp (T := pre.branch ())
        (f := fun σ => graphRun inside setup S .canonical test (next ()) c h log
          (MatrixMap.conj (fullOp inside setup k E) σ))
        (RootComparison.comp (T := MatrixMap.conj (fullOp inside setup k E)) (ih () c h log)
          (MatrixMap.isCP_conj _) (full_tni inside setup k E)) (pre.isCP_branch ())
        (fun _ hp => pre.trace_re_branch_apply_le () hp)
    | inr m =>
      have b (c' : NonceCache) := RootComparison.instrument
        ((compressedRuntime D DigestBits).run₂ .instruments
          (coveragePort D inside setup c'.installed (.inr m) E e h)) fun z : SigningResult =>
        ih z.2 c' (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
      exact nonce_comparison S c m.frame b

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
