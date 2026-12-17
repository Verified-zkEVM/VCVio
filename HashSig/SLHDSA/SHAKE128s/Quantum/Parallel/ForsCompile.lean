/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsSignCompile

/-!
# Compiling bounded public programs to projected FORS ledger derivations

The induction carries the database records and nonce-log agreement over
the actual substate at each program point. A direct call first exposes its
ports by a local relabelling. It spends one round and exactly its width
in points. A classical request spends only a signing attempt.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp ForsCoverage

variable {B : ℕ} {D S : Finset Bytes} {A : QReg}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S) (κ : ℝ) (q s : ℕ)
local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)

open Classical in
/-- Account for a routed batch and its port relabelling on an arbitrary incoming state. -/
theorem certify_batch (k : ℕ) (E : QReg) (e : A ≃ (lanes k) × E)
    (next : Payoff D (QReg.of ((lanes k) × E))) (t Q : ℕ) (c : NonceCache)
    (h : List HashOutput) (log : Game.SigningLog) (ρ : SubState (A × DB))
    (ht : t + 1 ≤ q) (hk : k ≤ Q)
    (cont : Certified inside setup scope κ q s (Q - k) (t + 1) c h log
      (overlayPost inside setup h k E (((SubInstrument.relabel e).frame DB).post ρ ())) next) :
    Certified inside setup scope κ q s Q t c h log ρ (batchStep inside setup κ q s k E e next) := by
  unfold Certified batchStep
  by_cases stopped : servedLoadGuard h = true
  · simp only [Observable.stop, stopped, ↓reduceIte]
    exact LedgerRun.stop _ _ _ _ _
  have live := Bool.eq_false_iff.mpr stopped
  simp only [Observable.stop, stopped]
  let op : LocalSig.instruments.{0}.Op A :=
    ⟨Unit, fun _ => QReg.of ((lanes k) × E), SubInstrument.relabel e⟩
  have act {p a : ℝ≥0∞} (r : LedgerRun inside setup scope κ q s
      (QReg.of ((lanes k) × E)) t Q c h (((SubInstrument.relabel e).frame DB).post ρ ()) p a) :
      LedgerRun inside setup scope κ q s A t Q c h ρ p a := by
    have b := LedgerRun.act (inside := inside) (setup := setup) (scope := scope)
      (κ := κ) (q := q) (s := s) op t Q c h ρ (fun _ => p) (fun _ => a) (fun _ => r)
    change LedgerRun _ _ _ _ _ _ _ _ _ _ _ _ (∑' _ : Unit, p) (∑' _ : Unit, a) at b
    simpa only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] using b
  apply act
  have run := LedgerRun.batch t k (Q - k) ht c h E _ live _ _ cont
  rw [Nat.sub_add_cancel hk] at run
  exact run

/-- A choice of equality decision procedure has no effect on a ledger certificate. -/
private theorem certified_congr_decEq {U : Type} [Fintype U] {d₁ d₂ : DecidableEq U}
    {Q t : ℕ} {c : NonceCache} {h : List HashOutput} {log : Game.SigningLog}
    {ρ : SubState (U × DB)} {f : Payoff D (@QReg.of U _ d₁)}
    (run : Certified (A := @QReg.of U _ d₁) inside setup scope κ q s Q t c h log ρ f) :
    Certified (A := @QReg.of U _ d₂) inside setup scope κ q s Q t c h log ρ f := by
  cases Subsingleton.elim d₁ d₂
  exact run

/-- All branches of a public program satisfy the ledger rules. The terminal
certificate follows from the recorded database and the log maintained by the fold. -/
theorem compile (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B A) (cover : frames p ⊆ scope.frames)
    {t r Q n : ℕ} (depth : p.IsQueryChargeBound rounds r)
    (work : p.IsQueryChargeBound points Q) (sign : p.IsQueryChargeBound requests n)
    (ht : t + r ≤ q) {c : NonceCache} {h : List HashOutput} (hs : h.length + n ≤ s)
    {log : Game.SigningLog} (track : NonceLogTracks c log)
    {records : SigningRecords} {ρ : SubState (A × DB)}
    (hist : RecordedSigningHistory D setup records c h ρ.matrix) :
    Certified inside setup scope κ q s Q t c h log ρ (evaluate inside setup κ q s S p) := by
  classical
  induction p using QuantumComp.inductionOn generalizing t r Q n c h log records with
  | pure A y =>
    refine LedgerRun.finish (W := A) ⟨rfl, y, log⟩ t Q c h ρ (by omega) hist.total track ?_
    intro f sig hf _
    apply scope.raw f _ sig.randomizer
    apply cover
    change f ∈ y.message.frame.toList.toFinset
    change y.message.frame = some f at hf
    simp [hf]
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at depth work sign
    refine LedgerRun.act o.val t Q c h ρ
      (fun z => evaluate inside setup κ q s S (next z) .coverage t c h log
        (((LocalSig.Interp.instruments o.val).frame DB).post ρ z))
      (fun z => evaluate inside setup κ q s S (next z) .charge t c h log
        (((LocalSig.Interp.instruments o.val).frame DB).post ρ z)) ?_
    intro z
    exact ih z ((frames_prim o next z).trans cover) (depth z) (work z) (sign z)
      ht hs track (hist.instrument o.val z)
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at depth work sign
    cases i with
    | inl k =>
      have hr : 1 ≤ r := depth.1
      have hk : k ≤ Q := work.1
      let cont := evaluate inside setup κ q s S (next ())
      refine certify_batch inside setup scope κ q s k E e
        cont t Q c h log ρ (by omega) hk ?_
      have pre := hist.localPost (W := QReg.of ((lanes k) × E)) (SubInstrument.relabel e) ()
      exact certified_congr_decEq inside setup scope κ q s
        (ih () cover (depth.2 ()) (work.2 ()) (sign.2 ())
        (by change t + 1 + (r - 1) ≤ q; omega) hs track (pre.overlay inside separated k E))
    | inr m =>
      have hn : 1 ≤ n := sign.1
      obtain ⟨perm, contain⟩ := sign_support setup m E e next cover
      refine certify_sign inside setup scope κ q s m E e
        (fun z => evaluate inside setup κ q s S (next z)) t Q c h log ρ records hist track
        (by omega) perm ?_
      intro z c' recs ok kept log'
      have len := (length_referenceLedger_le (B := B) (.inr m) z h).2
      exact ih z.2 (contain z c ok) (depth.2 z.2) (work.2 z.2) (sign.2 z.2) ht
        (by change (referenceLedger X (.inr m) z h).length + (n - 1) ≤ s; omega) log' kept

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
