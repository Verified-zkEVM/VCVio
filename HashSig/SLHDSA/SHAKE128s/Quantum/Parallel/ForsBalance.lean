/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsFull
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsTraceSteps

/-!
# Conservation of mass for the adaptive projected experiment

The loss at every projected call and the deficit of each local instrument
are evaluated on the actual incoming substate. Signing sums over the same
nonce and private result as the coverage evaluator.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup) (S : Finset Bytes)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- Where a unit of mass leaves the computation. -/
inductive Exit where
  /-- A terminal submission, before testing coverage. -/
  | terminal
  /-- A direct query fails the structural projection. -/
  | projection
  /-- A local operation loses trace. -/
  | discard
  deriving DecidableEq

/-- Total mass exiting at the chosen type of step, with the current history. -/
@[expose] noncomputable def exitMass (p : Program B A) :
    Exit → NonceCache → List HashOutput → SubState (A × DB) → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => Exit → NonceCache → List HashOutput → SubState (U × DB) → ℝ≥0∞)
    (fun _ _ kind _ _ ρ => if kind = .terminal then ENNReal.ofReal ρ.matrix.trace.re else 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun kind c h ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame DB
          let missing := ENNReal.ofReal ρ.matrix.trace.re -
            ∑' z, ENNReal.ofReal (op.post ρ z).matrix.trace.re
          (if kind = .discard then missing else 0) +
            ∑' z, next (.up z) kind c h (op.post ρ z)
      | .query (.inl k) E e => fun kind c h ρ =>
          let input := ((SubInstrument.relabel e).frame DB).post ρ ()
          (if kind = .projection then
            potential (1 - goodProjector (projectedTargets D setup h)) input.matrix else 0) +
            next (.up ()) kind c h (overlayPost inside setup h k E input)
      | .query (.inr m) E e => fun kind c h ρ =>
          withSigningNonce S c m.frame fun c' => ∑' z : SigningResult,
            next (.up z.2) kind c' (referenceLedger Addr (.inr m) z h)
              (deferredPortPost inside setup (.inr m) E e c' h ρ z)) p

/-- The mass at submission and both sources of lost trace exhaust the input.
No guard, prefix separation, or losslessness assumption is needed. -/
theorem exitMass_add (p : Program B A) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × DB)) (total : CompressedTotalTable ρ.matrix) :
    exitMass inside setup S p .discard c h ρ +
      (exitMass inside setup S p .projection c h ρ + exitMass inside setup S p .terminal c h ρ) =
        ENNReal.ofReal ρ.matrix.trace.re := by
  classical
  induction p using QuantumComp.inductionOn generalizing c h with
  | pure A y =>
    change 0 + (0 + ENNReal.ofReal ρ.matrix.trace.re) = _
    rw [zero_add, zero_add]
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    let out := fun kind => ∑' z, exitMass inside setup S (next z) kind c h (op.post ρ z)
    let t := ∑' z, ENNReal.ofReal (op.post ρ z).matrix.trace.re
    change (ENNReal.ofReal ρ.matrix.trace.re - t + out .discard) +
      ((0 + out .projection) + (0 + out .terminal)) = _
    rw [zero_add, zero_add, add_assoc]
    refine Eq.trans ?_ (tsub_add_cancel_of_le (tsum_ofReal_trace_post_le op ρ))
    congr 1
    unfold out
    rw [← tsum_add, ← tsum_add]
    exact tsum_congr fun z => ih z c h _ (total_frame (LocalSig.Interp.instruments o.val) ρ total z)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      let post := overlayPost inside setup h k E input
      let out := fun kind => exitMass inside setup S (next ()) kind c h post
      let loss := potential (1 - goodProjector (projectedTargets D setup h)) input.matrix
      change (0 + out .discard) + ((loss + out .projection) + (0 + out .terminal)) = _
      have kept := total_frame (A := A) (SubInstrument.relabel e) ρ total ()
      have bound := overlayPost_loss_add_trace inside setup h k E input kept
      have sum : out .discard + (out .projection + out .terminal) =
          ENNReal.ofReal post.matrix.trace.re :=
        ih () c h post (total_overlay inside setup h k E input kept)
      rw [zero_add, zero_add, add_assoc loss, add_left_comm, sum]
      refine bound.trans ?_
      unfold input
      rw [DSubInstrument.matrix_post, SubInstrument.frame_relabel]
      exact congrArg (fun z : ℂ => ENNReal.ofReal z.re)
        (SubInstrument.trace_relabel_branch_apply (e.prodCongr (Equiv.refl DB)) ρ.matrix)
    | inr m =>
      let out := fun kind c' (z : SigningResult) =>
        exitMass inside setup S (next z.2) kind c' (referenceLedger Addr (.inr m) z h)
          (deferredPortPost inside setup (.inr m) E e c' h ρ z)
      let avg := fun kind => withSigningNonce S c m.frame fun c' => ∑' z, out kind c' z
      change avg .discard + (avg .projection + avg .terminal) = _
      unfold avg
      rw [← withSigningNonce_add, ← withSigningNonce_add]
      refine Eq.trans ?_ (withSigningNonce_const S c m.frame _)
      congr 1
      funext c'
      rw [← tsum_add, ← tsum_add]
      refine Eq.trans ?_ (sign_trace inside setup m E e c' h ρ)
      exact tsum_congr fun z => ih z.2 _ _ _ (total_sign inside setup m E e c' h ρ total z)

private theorem relabel_post_eq {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] {d₁ d₂ : DecidableEq V} (e : U ≃ V) (ρ : SubState (U × DB)) :
    ((@SubInstrument.relabel U V _ _ _ d₁ e).frame DB).post ρ () =
      ((@SubInstrument.relabel U V _ _ _ d₂ e).frame DB).post ρ () := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The accepting coverage outcome is dominated by the terminal trace of exactly
the same calls. Zero-weight signing branches require no continuation bound. -/
theorem full_le_terminal (p : Program B A) (t : ℕ) (log : Game.SigningLog)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    evaluate inside setup 0 0 0 S p .full t c h log ρ ≤
      exitMass inside setup S p .terminal c h ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing t c h log with
  | pure A y => exact full_le_trace inside setup S (QuantumComp.pure y : Program B A) t c h log ρ
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    exact (tsum_le_tsum fun z => ih z t log c h (op.post ρ z)).trans le_add_self
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      let post := overlayPost inside setup h k E input
      let cont := evaluate inside setup 0 0 0 S (next ())
      change batchStep inside setup 0 0 0 k E e cont
        .full t c h log ρ ≤ 0 + exitMass inside setup S (next ()) .terminal c h post
      unfold batchStep
      dsimp only [Observable.stop, Bool.false_eq_true, ↓reduceIte]
      erw [zero_add, ite_eq_right Bool.false_ne_true]
      have b := ih () (t + 1) log c h post
      unfold cont
      refine le_trans (le_of_eq ?_) b
      apply congrArg (evaluate inside setup 0 0 0 S (next ()) .full (t + 1) c h log)
      exact congrArg (overlayPost inside setup h k E) (relabel_post_eq e ρ)
    | inr m =>
      let cont := fun z => evaluate inside setup 0 0 0 S (next z)
      change signStep inside setup S m E e cont .full t c h log ρ ≤
        withSigningNonce S c m.frame fun c' => ∑' z : SigningResult,
          exitMass inside setup S (next z.2) .terminal c' (referenceLedger Addr (.inr m) z h)
            (deferredPortPost inside setup (.inr m) E e c' h ρ z)
      unfold signStep
      dsimp only [Observable.stop, Bool.false_eq_true, ↓reduceIte]
      apply withSigningNonce_mono
      intro c'
      refine tsum_le_tsum fun z => ?_
      split
      · exact zero_le
      exact ih z.2 t _ _ _ _

variable (p : Program B A) (initial : SubState A)

/-- The total terminal, discarded or projected mass of a public program from the
initially empty database. -/
@[expose] noncomputable def exits (kind : Exit) : ℝ≥0∞ :=
  exitMass (inside := Wire.inside setup.pk p) setup (frames p) p kind (fun _ => none) []
    (initial.prod (SubState.basis Database.empty))

/-- Exact accounting on the adaptive program at any setup. The discarded mass
belongs to local operations and the projection mass belongs to direct batches. -/
theorem exits_add :
    exits setup p initial .discard +
      (exits setup p initial .projection + exits setup p initial .terminal) =
        ENNReal.ofReal initial.matrix.trace.re := by
  have total := compressedTotalTable_prod_init (X := ↥(domain setup.pk p)) (Y := DigestBits) initial
  rw [compressedRuntime_init] at total
  unfold exits
  rw [exitMass_add _ _ _ _ _ _ _ total, SubState.matrix_prod, Matrix.trace_kronecker,
    SubState.trace_basis, mul_one]

/-- The unstopped fresh-coverage test consumes only the surviving mass. -/
theorem fullMass_le_terminal :
    fullMass setup p initial ≤ exits setup p initial .terminal :=
  full_le_terminal (Wire.inside setup.pk p) setup (frames p) p 0 [] _ _ _

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
