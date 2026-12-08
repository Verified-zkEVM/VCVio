/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Sampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.FirstFrameSigning

/-!
# Signing nonces drawn during the compressed-oracle run

At a fresh signing frame an independent nonce is installed before the honest
digest read. The cache persists across coherent direct calls and local instruments.
Branch continuations operate on the full unnormalized joint state.
-/

public section

open Quantum OracleComp OracleSpec IPFunctor MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp QuantumGame ForsCoverage

/-- The nonce installed at each previously signed in-tape frame. -/
abbrev NonceCache := Bytes → Option Digest

/-- The average of `f` over the outputs of `p`, written as the sum of `f` against the output
masses. -/
noncomputable def expectMass {α : Type} (p : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, Pr{let y ← p}[y = a] * f a

/-- The average is the sum of `f` against the output masses. -/
theorem expectMass_def {α : Type} (p : ProbComp α) (f : α → ℝ≥0∞) :
    expectMass p f = ∑' a, Pr{let y ← p}[y = a] * f a := by
  unfold expectMass
  rfl

/-- The average of a sum is the sum of the averages. -/
theorem expectMass_tsum {α : Type} {β : Type*} (p : ProbComp α) (f : α → β → ℝ≥0∞) :
    expectMass p (fun a => ∑' b, f a b) = ∑' b, expectMass p (fun a => f a b) := by
  unfold expectMass
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_comm

/-- A constant added to every outcome is added once to the average. -/
theorem add_expectMass {α : Type} (p : ProbComp α) (x : ℝ≥0∞) (f : α → ℝ≥0∞) :
    x + expectMass p f = expectMass p (fun a => x + f a) := by
  unfold expectMass
  simp only [mul_add, tsum_add]
  rw [tsum_prEvent_mul_of_const_on_support _ (fun _ _ => rfl)]

/-- Complete the cache with the raw suffix tape at uninstalled frames. -/
noncomputable def NonceCache.complete (S : Finset Bytes) (c : NonceCache) (t : S → HashOutput)
    (f : Bytes) : Digest := (c f).getD (signingTapeMemo S t f)

/-- With an empty cache the completion is the original finite suffix tape. -/
@[simp] theorem NonceCache.complete_empty (S : Finset Bytes) (t : S → HashOutput) :
    NonceCache.complete S (fun _ => none) t = signingTapeMemo S t := by
  funext f
  simp [NonceCache.complete]

open NonceCache

/-- Read an installed nonce, with the raw table's default on an absent frame. -/
noncomputable def NonceCache.installed (c : NonceCache) (f : Bytes) : Digest :=
  (c f).getD (Hashing.truncate (Classical.arbitrary HashOutput))

/-- A cache updated at a frame reads back the nonce installed there. -/
@[simp] theorem NonceCache.installed_update_self (c : NonceCache) (f : Bytes) (v : Digest) :
    NonceCache.installed (Function.update c f (some v)) f = v := by
  simp [NonceCache.installed]

/-- The cache that has installed `memo` at every frame. -/
def NonceCache.ofMemo (memo : Bytes → Digest) : NonceCache := fun f => some (memo f)

/-- The cache of a memo holds the memo's value at every frame. -/
@[simp] theorem NonceCache.ofMemo_apply (memo : Bytes → Digest) (f : Bytes) :
    NonceCache.ofMemo memo f = some (memo f) := by
  unfold NonceCache.ofMemo
  rfl

/-- The cache of a memo reads back the memo. -/
@[simp] theorem NonceCache.installed_ofMemo (memo : Bytes → Digest) :
    NonceCache.installed (NonceCache.ofMemo memo) = memo := by
  funext f
  simp [NonceCache.installed]

private theorem complete_fresh (S : Finset Bytes) (c : NonceCache) (f : S)
    (fresh : c f = none) (g : (Bytes → Digest) → ℝ≥0∞) :
    expectMass ($ᵗ (S → HashOutput)) (fun t => g (complete S c t)) =
      expectMass ($ᵗ Digest) (fun v => expectMass ($ᵗ (S → HashOutput))
        (fun t => g (complete S (Function.update c f.val (some v)) t))) := by
  classical
  let use := fun (m : Bytes → Digest) => g (fun b => (c b).getD (m b))
  have law := signingTapeMemo_resample S f (fun _ => ()) (fun _ _ => rfl)
    (fun _ m _ => pure (use m))
  let : MeasurableSpace ℝ≥0∞ := ⊤
  have eq := congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ z, z ∂μ) law.evalDist_eq
  simp only [lintegral_evalDist_eq_tsum] at eq
  simp_rw [tsum_prEvent_bind_mul, tsum_prEvent_pure_mul] at eq
  refine eq.trans ?_
  apply congrArg (expectMass ($ᵗ Digest))
  funext v
  apply congrArg (expectMass ($ᵗ (S → HashOutput)))
  funext t
  apply congrArg g
  funext b
  by_cases h : b = f.val
  · subst b
    simp [Function.update_self, complete, fresh]
  · simp [complete, Function.update_of_ne h]

variable {B : ℕ}
/-- The framed message whose nonce the source port may inspect. -/
def portFrame : (referenceSpec (QuantumGame.Address B)).Port → Option Bytes
  | .inl _ => none
  | .inr m => m.frame

/-- A direct call names no frame. -/
@[simp] theorem portFrame_inl (u : Unit) : portFrame (B := B) (.inl u) = none := by
  unfold portFrame; rfl

/-- A signing call names its request's frame. -/
@[simp] theorem portFrame_inr (m : Message) : portFrame (B := B) (.inr m) = m.frame := by
  unfold portFrame; rfl

/-- A direct call and a malformed signing request leave the cache alone. A fresh
in-tape frame draws one uniform nonce. A repeat observes its installed value. -/
noncomputable def withSigningNonce (S : Finset Bytes) (c : NonceCache)
    (frame : Option Bytes) (next : NonceCache → ℝ≥0∞) : ℝ≥0∞ :=
  match frame with
  | some f => if f ∈ S ∧ c f = none then
      expectMass ($ᵗ Digest) fun v => next (Function.update c f (some v))
    else next c
  | none => next c

/-- A first request in the suffix domain averages its continuation over a new
uniform 128-bit nonce, leaving the other installed values in place. -/
theorem withSigningNonce_fresh {S : Finset Bytes} {c : NonceCache} {f : Bytes}
    (mem : f ∈ S) (fresh : c f = none) (next : NonceCache → ℝ≥0∞) :
    withSigningNonce S c (some f) next =
      ∑' v, Pr{let y ← ($ᵗ Digest : ProbComp _)}[y = v] * next (Function.update c f (some v)) := by
  rw [withSigningNonce, ite_eq_left ⟨mem, fresh⟩]
  rfl

/-- A request for an installed frame runs its continuation on the same cache. -/
theorem withSigningNonce_repeat {S : Finset Bytes} {c : NonceCache} {f : Bytes} {v : Digest}
    (known : c f = some v) (next : NonceCache → ℝ≥0∞) :
    withSigningNonce S c (some f) next = next c := by
  simp [withSigningNonce, known]

/-- A call naming no frame runs its continuation on the same cache. -/
@[simp] theorem withSigningNonce_none (S : Finset Bytes) (c : NonceCache)
    (next : NonceCache → ℝ≥0∞) : withSigningNonce S c none next = next c := by
  rw [withSigningNonce]

/-- With an empty suffix domain no nonce is drawn. -/
@[simp] theorem withSigningNonce_empty (c : NonceCache) (frame : Option Bytes)
    (next : NonceCache → ℝ≥0∞) : withSigningNonce ∅ c frame next = next c := by
  cases frame <;> simp [withSigningNonce]

/-- The cache of a memo has installed every frame, so no nonce is drawn. -/
@[simp] theorem withSigningNonce_ofMemo (S : Finset Bytes) (memo : Bytes → Digest)
    (frame : Option Bytes) (next : NonceCache → ℝ≥0∞) :
    withSigningNonce S (NonceCache.ofMemo memo) frame next = next (NonceCache.ofMemo memo) := by
  cases frame <;> simp [withSigningNonce]

/-- **Lazy nonce at one request.** Let `g memo future` read `memo` only at the requested frame.
Drawing the request's nonce if it is fresh, and then averaging over the suffix tapes that complete
the new cache, gives the average over the suffix tapes that complete the old cache, with the
completion read both at the request and afterwards. -/
theorem withSigningNonce_expectMass_complete (S : Finset Bytes) (c : NonceCache)
    (frame : Option Bytes)
    (g : (Bytes → Digest) → (Bytes → Digest) → ℝ≥0∞)
    (depends : ∀ m m' future, (∀ f, frame = some f → m f = m' f) → g m future = g m' future) :
    withSigningNonce S c frame (fun c' => expectMass ($ᵗ (S → HashOutput))
      (fun t => g (installed c') (complete S c' t))) =
      expectMass ($ᵗ (S → HashOutput)) (fun t => g (complete S c t) (complete S c t)) := by
  classical
  cases frame with
  | none =>
    exact congrArg (expectMass _) (funext (fun t => depends _ _ _ (by simp)))
  | some f =>
    by_cases h : f ∈ S ∧ c f = none
    · rw [withSigningNonce, ite_eq_left h, complete_fresh S c ⟨f, h.1⟩ h.2 (fun m => g m m)]
      apply congrArg (expectMass _)
      funext v
      apply congrArg (expectMass _)
      funext t
      apply depends
      rintro b hb
      obtain rfl := Option.some.inj hb
      simp [installed, complete]
    · rw [withSigningNonce, ite_eq_right h]
      apply congrArg (expectMass _)
      funext t
      apply depends
      rintro b hb
      obtain rfl := Option.some.inj hb
      by_cases hs : f ∈ S
      · cases hc : c f with
        | none => exact False.elim (h ⟨hs, hc⟩)
        | some v => simp [installed, complete, hc]
      · simp [installed, complete, signingTapeMemo, extendTable, hs]

variable (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)

private theorem coveragePort_congr {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port)
    (E : QReg) (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (served : List HashOutput)
    (m m' : Bytes → Digest) (agree : ∀ f, portFrame i = some f → m f = m' f) :
    coveragePort D inside setup m i E e served = coveragePort D inside setup m' i E e served := by
  cases i with
  | inl u => cases u; rfl
  | inr msg =>
    simp only [coveragePort, coverageSign]
    cases hf : msg.frame with
    | none => rfl
    | some f => simp only [agree f hf]

variable (R : QuantumRuntime (qromSpec D DigestBits)) (S : Finset Bytes)

/-- Whole-run payoff with an initially partial nonce cache. The signing transition
draws only an absent in-tape nonce, then reads the honest digest from the shared
runtime. Every branch receives its own cache, ledger and unnormalized joint state. -/
noncomputable def deferredMemoRun {Z : QReg → Type} {A : QReg}
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A) :
    NonceCache → List HashOutput → SubState (A × R.D) → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor LocalSig.instruments.{0}
      (referenceSpec (QuantumGame.Address B)))
    (D := fun U => NonceCache → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (fun U y _ h ρ => finish U y h ρ)
    (fun _ cmd next => match cmd with
      | .prim o => fun c h ρ => ∑' b, next (ULift.up b) c h
          (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
      | .query i E e => fun c h ρ => withSigningNonce S c (portFrame i) fun c' =>
          let call := coveragePort D inside setup (installed c') i E e h
          ∑' r, next (ULift.up r) c' (referenceLedger _ i r h)
            ((R.run₂ .instruments call).post ρ r)) x

/-- A returned value invokes the terminal observer on the current branch. -/
theorem deferredMemoRun_pure {Z : QReg → Type} {A : QReg}
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (y : Z A) (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    deferredMemoRun D inside setup R S finish (QuantumComp.pure y) c h ρ = finish A y h ρ := by
  unfold deferredMemoRun
  rfl

/-- A local instrument sums the continuation over its unnormalized posts with
the incoming cache and disclosure history. -/
theorem deferredMemoRun_primBind {Z : QReg → Type} {A : QReg}
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (o : LocalSig.instruments.Op A) (k : ∀ b, QuantumComp _ (referenceSpec (QuantumGame.Address B))
      Z (LocalSig.instruments.next o b)) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × R.D)) :
    deferredMemoRun D inside setup R S finish (QuantumComp.primBind o k) c h ρ =
      ∑' b, deferredMemoRun D inside setup R S finish (k b) c h
        (((LocalSig.Interp.instruments o).frame R.D).post ρ b) := by
  unfold deferredMemoRun
  rfl

/-- A source port installs its signing nonce before the compiled physical call.
Each continuation receives the call's actual post and the updated ledger. -/
theorem deferredMemoRun_queryBind {Z : QReg → Type} {A : QReg}
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E)
    (k : ∀ _ : (referenceSpec (QuantumGame.Address B)).Result i,
      QuantumComp _ _ Z (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × E)))
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    deferredMemoRun D inside setup R S finish (QuantumComp.queryBind i E e k) c h ρ =
      withSigningNonce S c (portFrame i) fun c' => ∑' r,
        deferredMemoRun D inside setup R S finish (k r) c' (referenceLedger _ i r h)
          ((R.run₂ .instruments
            (coveragePort D inside setup (installed c') i E e h)).post ρ r) := by
  unfold deferredMemoRun
  rfl

private theorem mass_bind {A : Type*} [Fintype A] {ι : Type*} {U : ι → Type*}
    [∀ i, Fintype (U i)] {W : Type*} [Fintype W] {β : Type*} [MeasurableSpace β]
    (p : DSubInstrument A ι U) (k : ∀ i, SubInstrument (U i) W β)
    (ρ : SubState A) {event : Set β} (he : MeasurableSet event) :
    (p.bind k).outcomeMeasure ρ event = ∑' b, (k b).outcomeMeasure (p.post ρ b) event := by
  rw [DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ he]

/-- Completing a partial cache with a uniform suffix tape before the run gives
the same mass as sampling its missing signing nonces inside the transitions.
The finishing instrument may inspect every returned value and the final ledger. -/
theorem deferredMemoRun_eq_completed {Z : QReg → Type} {A W : QReg} {β : Type}
    [MeasurableSpace β] (event : Set β) (he : MeasurableSet event)
    (finish : ∀ U, Z U → List HashOutput → QComp (qromSpec D DigestBits) U W β)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    deferredMemoRun D inside setup R S
      (fun U y g σ => (R.run₂ .instruments (finish U y g)).outcomeMeasure σ event) x c h ρ =
      ∑' t, Pr{let y ← ($ᵗ (S → HashOutput) : ProbComp _)}[y = t] *
        (R.run₂ .instruments (compileCoverage D inside setup (NonceCache.complete S c t) finish x h)
          ).outcomeMeasure ρ event := by
  let score := fun U y g σ => (R.run₂ .instruments (finish U y g)).outcomeMeasure σ event
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y =>
    exact (tsum_prEvent_mul_of_const_on_support _ (fun _ _ => rfl)).symm
  | primBind A o k ih =>
    let post := fun b => ((LocalSig.Interp.instruments o).frame R.D).post ρ b
    change (∑' b, deferredMemoRun D inside setup R S score (k b) c h (post b)) = _
    refine (tsum_congr (fun b => ih b c h (post b))).trans ?_
    refine (expectMass_tsum _ _).symm.trans ?_
    apply congrArg (expectMass _)
    funext t
    change _ = (R.run₂ .instruments (QuantumComp₂.primBind o (fun b =>
      compileCoverage D inside setup (complete S c t) finish (k b) h))).outcomeMeasure ρ event
    erw [QuantumRuntime.run₂_primBind, mass_bind _ _ ρ he]
  | queryBind A i E e k ih =>
    let after := fun r => referenceLedger _ i r h
    let post := fun m r => (R.run₂ .instruments (coveragePort D inside setup m i E e h)).post ρ r
    let g := fun m future => ∑' r, (R.run₂ .instruments
      (compileCoverage D inside setup future finish (k r) (after r))).outcomeMeasure
        (post m r) event
    change withSigningNonce S c (portFrame i) (fun c' => ∑' r,
      deferredMemoRun D inside setup R S score (k r) c' (after r) (post (installed c') r)) = _
    calc
      _ = withSigningNonce S c (portFrame i) (fun c' => expectMass ($ᵗ (S → HashOutput))
            (fun t => g (installed c') (complete S c' t))) := by
        apply congrArg (withSigningNonce S c (portFrame i))
        funext c'
        exact (tsum_congr (fun r => ih r c' (after r) (post (installed c') r))).trans
          (expectMass_tsum _ _).symm
      _ = _ := by
        rw [withSigningNonce_expectMass_complete S c (portFrame i) g (by
          intro m m' future agree
          simp only [g, post, coveragePort_congr D inside setup i E e h m m' agree])]
        apply congrArg (expectMass _)
        funext t
        change _ = (R.run₂ .instruments ((coveragePort D inside setup (complete S c t) i E e h).bind
          (fun r => compileCoverage D inside setup (complete S c t) finish (k r)
            (after r)))).outcomeMeasure ρ event
        erw [QuantumRuntime.run₂_bind, mass_bind _ _ ρ he]

end SLHDSA.SHAKE128s.CanonicalOverlay
