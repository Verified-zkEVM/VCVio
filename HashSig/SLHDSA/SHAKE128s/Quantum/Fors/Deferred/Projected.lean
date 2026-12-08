/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedReference
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Signing nonces drawn during the projected reference run

`deferredProjectedRun` runs a program against the projected reference (`projectedSteps`) while
it draws the signing nonces lazily. Its history is a nonce cache and the disclosure ledger. A
signing request for a fresh frame of the suffix domain `S` draws one uniform nonce before the
signing read, and every later request for that frame reads the installed nonce. Each call pays a
charge on its input, a ledger accepted by `stop` ends the branch with no further payoff, and a
returned value pays a terminal payoff.

## Main statements

* `projectedSteps_congr`: the projected steps read the memo only at the frame of the port.
* `deferredProjectedRun_eq_completed`: **lazy sampling.** For a charge and payoff that ignore the
  cache, drawing the nonces at first request gives the average over the uniform suffix tapes of
  the run with the completed cache and no further draws.
* `historyArrivalWeight_eq_deferredProjectedRun`: the arrival weight of the projected reference
  with a fixed memo is the run from the cache of that memo, with no stop and no payoff.
-/

public section

open Quantum Matrix OracleComp IPFunctor
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumComp QuantumRuntime QuantumGame ForsCoverage NonceCache

variable {B : ℕ} (D : Finset Bytes) (address : QuantumGame.Address B → D)

/-- The projected steps read the memo only at the frame of the port: a direct call reads none,
and a signing call reads its request's frame. -/
theorem projectedSteps_congr (setup : Setup) (memo memo' : Bytes → Digest)
    (served : List HashOutput) (i : (referenceSpec (QuantumGame.Address B)).Port)
    (agree : ∀ f, portFrame i = some f → memo f = memo' f) :
    projectedSteps D address setup memo served i =
      projectedSteps D address setup memo' served i := by
  cases i with
  | inl u => exact projectedSteps_inl_congr D address setup memo memo' served u
  | inr request =>
    rw [projectedSteps_inr, projectedSteps_inr]
    exact signStep_congr D setup memo memo' request (by simpa using agree)

/-- A weight on the call inputs of each port of the projected reference, chosen by the ledger. -/
abbrev ProjectedWeight (B : ℕ) (D : Finset Bytes) :=
  List HashOutput → ∀ i : (referenceSpec (QuantumGame.Address B)).Port,
    Matrix ((referenceSpec (QuantumGame.Address B)).In i × QReg.of (Database D DigestBits))
      ((referenceSpec (QuantumGame.Address B)).In i × QReg.of (Database D DigestBits)) ℂ → ℝ≥0∞

/-- **Projected reference with deferred signing nonces.** The history is the nonce cache and the
ledger. At a call whose ledger `stop` accepts, the branch ends with value zero. Otherwise, a
signing request whose frame lies in `S` and has no installed nonce first draws a uniform nonce for
that frame (`withSigningNonce`); every other call leaves the cache unchanged. The call then pays
`charge` of the cache on its input and runs every branch of the projected step at the installed
nonces. A returned value pays `finish` of the final cache, ledger and joint state. -/
noncomputable def deferredProjectedRun (S : Finset Bytes) (setup : Setup)
    (stop : List HashOutput → Bool) (charge : NonceCache → ProjectedWeight B D)
    {Z : QReg → Type} (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      Z A) :
    NonceCache → List HashOutput →
      Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor LocalSig.instruments.{0}
      (referenceSpec (QuantumGame.Address B)))
    (D := fun U => NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    (fun U y c h ρ => finish U y c h ρ)
    (fun _ cmd next => match cmd with
      | .prim o => fun c h ρ => ∑' b, next (ULift.up b) c h
          (((LocalSig.Interp.instruments o).frame (QReg.of (Database D DigestBits))).branch b ρ)
      | .query i E e => fun c h ρ => if stop h then 0 else
          withSigningNonce S c (portFrame i) fun c' =>
            charge c' h i (callInput e (QReg.of (Database D DigestBits)) ρ) +
              ∑' r, next (ULift.up r) c' (referenceLedger _ i r h)
                (((QuantumRuntime.mk (QReg.of (Database D DigestBits))
                  (SubState.basis Database.empty)
                  (projectedSteps D address setup (installed c') h)).queryStep i E e).branch r ρ))
    x

section run

variable (S : Finset Bytes) (setup : Setup) (stop : List HashOutput → Bool)
  {Z : QReg → Type}

/-- A returned value pays the terminal payoff. -/
theorem deferredProjectedRun_pure (charge : NonceCache → ProjectedWeight B D)
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (y : Z A) (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop charge finish
      (QuantumComp.pure (L := LocalSig.instruments.{0})
        (spec := referenceSpec (QuantumGame.Address B)) y) c h ρ = finish A y c h ρ := by
  unfold deferredProjectedRun
  rfl

/-- A local instrument sums the continuation over its branches, with the history unchanged. -/
theorem deferredProjectedRun_primBind (charge : NonceCache → ProjectedWeight B D)
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (o : LocalSig.instruments.{0}.Op A)
    (k : ∀ b, QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z
      (LocalSig.instruments.next o b)) (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop charge finish (QuantumComp.primBind o k) c h ρ =
      ∑' b, deferredProjectedRun D address S setup stop charge finish (k b) c h
        (((LocalSig.Interp.instruments o).frame (QReg.of (Database D DigestBits))).branch b ρ) := by
  unfold deferredProjectedRun
  rfl

/-- A call stops at a ledger accepted by `stop`. Otherwise it draws the nonce of a fresh signing
frame in `S`, pays its charge, and runs the continuation on every branch of the projected step
with the updated ledger. -/
theorem deferredProjectedRun_queryBind (charge : NonceCache → ProjectedWeight B D)
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (W : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × W)
    (k : (referenceSpec (QuantumGame.Address B)).Result i →
      QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z
        (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × W)))
    (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop charge finish (QuantumComp.queryBind i W e k)
        c h ρ =
      if stop h then 0 else withSigningNonce S c (portFrame i) fun c' =>
        charge c' h i (callInput e (QReg.of (Database D DigestBits)) ρ) +
          ∑' r, deferredProjectedRun D address S setup stop charge finish (k r) c'
            (referenceLedger _ i r h)
            (((QuantumRuntime.mk (QReg.of (Database D DigestBits))
              (SubState.basis Database.empty)
              (projectedSteps D address setup (installed c') h)).queryStep i W e).branch r ρ) := by
  unfold deferredProjectedRun
  rfl

/-- From the cache of a memo, which draws no nonce, a call that does not stop pays its charge and
runs the projected step at the memo. -/
theorem deferredProjectedRun_queryBind_ofMemo (charge : NonceCache → ProjectedWeight B D)
    (finish : ∀ U, Z U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (W : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × W)
    (k : (referenceSpec (QuantumGame.Address B)).Result i →
      QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z
        (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × W)))
    (memo : Bytes → Digest) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop charge finish (QuantumComp.queryBind i W e k)
        (NonceCache.ofMemo memo) h ρ =
      if stop h then 0 else
        charge (NonceCache.ofMemo memo) h i (callInput e (QReg.of (Database D DigestBits)) ρ) +
          ∑' r, deferredProjectedRun D address S setup stop charge finish (k r)
            (NonceCache.ofMemo memo) (referenceLedger _ i r h)
            (((QuantumRuntime.mk (QReg.of (Database D DigestBits))
              (SubState.basis Database.empty)
              (projectedSteps D address setup memo h)).queryStep i W e).branch r ρ) := by
  rw [deferredProjectedRun_queryBind, withSigningNonce_ofMemo, installed_ofMemo]

/-- **Lazy sampling for the projected reference.** For a charge and a payoff that ignore the
cache, drawing each missing nonce of `S` at its first request gives the average over the uniform
suffix tapes of the run on the cache completed by the tape, which draws no further nonce. -/
theorem deferredProjectedRun_eq_completed (charge : ProjectedWeight B D)
    (finish : ∀ U, Z U → List HashOutput →
      Matrix (U × QReg.of (Database D DigestBits)) (U × QReg.of (Database D DigestBits)) ℂ →
        ℝ≥0∞)
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      Z A) (c : NonceCache) (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    deferredProjectedRun D address S setup stop (fun _ => charge) (fun U y _ => finish U y) x
        c h ρ =
      ∑' t, Pr{let y ← ($ᵗ (S → HashOutput) : ProbComp _)}[y = t] *
        deferredProjectedRun D address ∅ setup stop (fun _ => charge) (fun U y _ => finish U y) x
          (NonceCache.ofMemo (complete S c t)) h ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y =>
    simp only [deferredProjectedRun_pure]
    exact (tsum_prEvent_mul_of_const_on_support _ (fun _ _ => rfl)).symm
  | primBind A o k ih =>
    simp only [deferredProjectedRun_primBind]
    refine (tsum_congr fun b => ih b c h _).trans ?_
    have swap := (expectMass_tsum ($ᵗ (S → HashOutput)) fun t b =>
      deferredProjectedRun D address ∅ setup stop (fun _ => charge) (fun U y _ => finish U y) (k b)
        (NonceCache.ofMemo (complete S c t)) h
        (((LocalSig.Interp.instruments o).frame (QReg.of (Database D DigestBits))).branch b ρ)).symm
    simpa only [expectMass_def] using swap
  | queryBind A i W e k ih =>
    simp only [deferredProjectedRun_queryBind_ofMemo]
    rw [deferredProjectedRun_queryBind]
    by_cases hs : stop h
    · simp [hs]
    simp only [hs, Bool.false_eq_true, ite_false]
    let post := fun (m : Bytes → Digest) r => ((QuantumRuntime.mk
      (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
      (projectedSteps D address setup m h)).queryStep i W e).branch r ρ
    let g := fun (m future : Bytes → Digest) =>
      charge h i (callInput e (QReg.of (Database D DigestBits)) ρ) + ∑' r,
        deferredProjectedRun D address ∅ setup stop (fun _ => charge) (fun U y _ => finish U y)
          (k r) (NonceCache.ofMemo future) (referenceLedger _ i r h) (post m r)
    calc
      _ = withSigningNonce S c (portFrame i) (fun c' => expectMass ($ᵗ (S → HashOutput))
            (fun t => g (installed c') (complete S c' t))) := by
        refine congrArg (withSigningNonce S c (portFrame i)) (funext fun c' => ?_)
        have step (r) : deferredProjectedRun D address S setup stop (fun _ => charge)
            (fun U y _ => finish U y) (k r) c' (referenceLedger _ i r h) (post (installed c') r) =
            expectMass ($ᵗ (S → HashOutput)) fun t => deferredProjectedRun D address ∅ setup stop
              (fun _ => charge) (fun U y _ => finish U y) (k r)
              (NonceCache.ofMemo (complete S c' t)) (referenceLedger _ i r h)
              (post (installed c') r) :=
          (ih r c' _ _).trans (expectMass_def _ _).symm
        rw [tsum_congr step, ← expectMass_tsum, add_expectMass]
      _ = expectMass ($ᵗ (S → HashOutput)) (fun t => g (complete S c t) (complete S c t)) := by
        refine withSigningNonce_expectMass_complete S c (portFrame i) g fun m m' future agree => ?_
        have hq : (QuantumRuntime.mk (QReg.of (Database D DigestBits))
            (SubState.basis Database.empty) (projectedSteps D address setup m h)).queryStep i W e =
            (QuantumRuntime.mk (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
              (projectedSteps D address setup m' h)).queryStep i W e := by
          unfold QuantumRuntime.queryStep
          dsimp only
          rw [projectedSteps_congr D address setup m m' h i agree]
        simp only [g, post, hq]
      _ = _ := expectMass_def _ _

end run

/-- **Arrival weight as a projected run.** The arrival weight of the projected reference with a
fixed memo is the run from the cache of that memo (`NonceCache.ofMemo`), with no nonce draws, no
stop and no terminal payoff. -/
theorem historyArrivalWeight_eq_deferredProjectedRun (setup : Setup) (memo : Bytes → Digest)
    (wt : ProjectedWeight B D) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (h : List HashOutput)
    (ρ : Matrix (A × QReg.of (Database D DigestBits)) (A × QReg.of (Database D DigestBits)) ℂ) :
    historyArrivalWeight (D := QReg.of (Database D DigestBits)) LocalSig.Interp.instruments
        (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) wt x h ρ =
      deferredProjectedRun D address ∅ setup (fun _ => false) (fun _ => wt)
        (fun _ _ _ _ _ => 0) x (NonceCache.ofMemo memo) h ρ := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y => rw [historyArrivalWeight_pure, deferredProjectedRun_pure]
  | primBind A o k ih =>
    rw [historyArrivalWeight_primBind, deferredProjectedRun_primBind]
    exact tsum_congr fun b => ih b _ _
  | queryBind A i W e k ih =>
    rw [historyArrivalWeight_queryBind, deferredProjectedRun_queryBind_ofMemo]
    simp only [Bool.false_eq_true, ite_false]
    exact congrArg _ (tsum_congr fun r => ih r _ _)

end SLHDSA.SHAKE128s.CanonicalOverlay
