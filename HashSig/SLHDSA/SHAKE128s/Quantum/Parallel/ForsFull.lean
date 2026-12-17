/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsGuardSign
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsUnstopped
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget

/-!
# Unstopped parallel FORS coverage

At the first guard crossing the guard budget pays for the entire remaining
trace. At a live history it contracts in expectation, spending the width
of each direct batch and one signing allowance per classical request.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage

variable {B : ℕ} {D S : Finset Bytes} {A : QReg}

local notation "DB" => Database D DigestBits

local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)

open Classical in
private theorem batch_guard
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (scope : SigningScope D setup.pk S)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (k : ℕ) (E : QReg) (e : A ≃ (lanes k) × E)
    (next : Payoff D (QReg.of ((lanes k) × E))) (t Q n : ℕ) (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) (ρ : SubState (A × DB))
    (live : servedLoadGuard h = false) (hk : k ≤ Q)
    (cont : let post := overlayPost inside setup h k E
                (((SubInstrument.relabel e).frame DB).post ρ ())
            next .full (t + 1) c h log post ≤ next .coverage (t + 1) c h log post +
              guardBudget (A := QReg.of ((lanes k) × E)) (Q - k) n (scope.unsigned c) h post) :
    batchStep inside setup 0 0 0 k E e next .full t c h log ρ ≤
      batchStep inside setup 0 0 0 k E e next .coverage t c h log ρ +
        guardBudget Q n (scope.unsigned c) h ρ := by
  have go := guard_overlay_le inside setup scope separated (Q - k) n c h k E
    (((SubInstrument.relabel e).frame DB).post ρ ())
  rw [Nat.sub_add_cancel hk] at go
  simp only [batchStep, Observable.stop, live, Bool.false_eq_true, ↓reduceIte]
  exact cont.trans (add_le_add le_rfl (go.trans (guardBudget_relabel_le
    (U := QReg.of ((lanes k) × E)) e Q n (scope.unsigned c) h h rfl ρ)))

/-- The guard comparison only needs total work and signing limits. -/
theorem full_le_live_add_guard
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (scope : SigningScope D setup.pk S)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B A) (cover : frames p ⊆ scope.frames)
    {Q n : ℕ} (work : p.IsQueryChargeBound points Q)
    (sign : p.IsQueryChargeBound requests n) (cap : n ≤ 2 ^ 64)
    (t : ℕ) (log : Game.SigningLog) {c : NonceCache} {h : List HashOutput}
    {records : SigningRecords} {ρ : SubState (A × DB)}
    (hist : RecordedSigningHistory D setup records c h ρ.matrix) :
    evaluate inside setup 0 0 0 S p .full t c h log ρ ≤
      evaluate inside setup 0 0 0 S p .coverage t c h log ρ +
        guardBudget Q n (scope.unsigned c) h ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing t Q n c h log records with
  | pure A y =>
    cases live : servedLoadGuard h
    · change freshCoveredFinish D setup A (W := A) ⟨rfl, y, log⟩ h ρ.matrix ≤
        (if servedLoadGuard h then 0 else freshCoveredFinish D setup A (W := A)
          ⟨rfl, y, log⟩ h ρ.matrix) + _
      rw [live]
      exact le_self_add
    · exact (full_le_trace inside setup S _ _ _ _ _ _).trans
        ((trace_le_guardBudget Q n _ _ live ρ).trans le_add_self)
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at work sign
    have b := tsum_le_tsum fun z => ih z ((frames_prim o next z).trans cover)
      (work z) (sign z) cap t log (hist.instrument o.val z)
    rw [tsum_add] at b
    exact b.trans (add_le_add le_rfl (tsum_guardBudget_frame_le
      (LocalSig.Interp.instruments o.val) Q n _ h ρ))
  | queryBind A i E e next ih =>
    by_cases stopped : servedLoadGuard h = true
    · exact (full_le_trace inside setup S _ _ _ _ _ _).trans
        ((trace_le_guardBudget Q n _ _ stopped ρ).trans le_add_self)
    have live := Bool.eq_false_iff.mpr stopped
    rw [isQueryChargeBound_queryBind_iff] at work sign
    cases i with
    | inl k =>
      have hk : k ≤ Q := work.1
      let cont := evaluate inside setup 0 0 0 S (next ())
      refine batch_guard inside setup scope separated k E e cont t Q n c h log ρ live hk ?_
      have pre := hist.localPost (W := QReg.of ((lanes k) × E)) (SubInstrument.relabel e) ()
      have b := ih () cover (work.2 ()) (sign.2 ()) cap (t + 1) log
        (pre.overlay inside separated k E)
      unfold guardBudget at b ⊢
      exact b
    | inr m =>
      have hn : 1 ≤ n := sign.1
      obtain ⟨perm, contain⟩ := sign_support setup m E e next cover
      have b := sign_guard inside setup scope m E e
        (fun z => evaluate inside setup 0 0 0 S (next z)) t Q (n - 1) c h log ρ records hist
        live (by omega) perm (fun z _ _ ok kept =>
          ih z.2 (contain z c ok) (work.2 z.2) (sign.2 z.2)
            (by change n - 1 ≤ 2 ^ 64; omega) t _ kept)
      rw [Nat.sub_add_cancel hn] at b
      exact b

variable (setup : Setup) (p : Program B A) (initial : SubState A)

/-- Terminal fresh-coverage mass of the projected public program, continuing
through all guard crossings. -/
@[expose] noncomputable def fullMass : ℝ≥0∞ :=
  evaluate (inside setup.pk p) setup 0 0 0 (frames p) p .full 0 (fun _ => none) [] []
    (initial.prod (SubState.basis Database.empty))

variable {Q s : ℕ} (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
  (work : p.IsQueryChargeBound points Q) (sign : p.IsQueryChargeBound requests s)
  (cap : s ≤ 2 ^ 64)
include separated work sign cap

/-- The additive guard allowance is linear in the point cap. -/
theorem fullMass_le_liveMass :
    fullMass setup p initial ≤ liveMass setup p initial + (2 / 2 ^ 60 + 5 * Q / 2 ^ 128) := by
  have b := full_le_live_add_guard (inside setup.pk p) setup (scope setup.pk p) separated p
    (Finset.Subset.refl _) work sign cap 0 [] (recordedSigningHistory_init _ setup initial)
  exact b.trans (add_le_add le_rfl (guardBudget_init_le Q s cap _ initial))

/-- Work and depth bound the unstopped fresh-coverage test for every public program
at a separated setup in the projected, deferred experiment. -/
theorem fullMass_le {q : ℕ} (depth : p.IsQueryChargeBound rounds q)
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    fullMass setup p initial ≤ ((q : ℝ≥0∞) + 1) *
      ENNReal.ofReal (kappaGuardRate κ * harmonic q + liveScale) + Q * forsPointPrice κ q +
        (2 / 2 ^ 60 + 5 * Q / 2 ^ 128) :=
  (fullMass_le_liveMass setup p initial separated work sign cap).trans
    (add_le_add (liveMass_le setup p initial separated depth work sign hκ cap) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
