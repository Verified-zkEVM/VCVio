/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Fischlin.Completeness
public import VCVio.OracleComp.ProbComp.ScorePolynomial
import all VCVio.CryptoFoundations.Fischlin.Completeness

/-!
# Exact completeness of Fischlin signing

A score m has one direction per threshold strictly below m. For a fresh search, subtract
adjacent minimum tails to obtain each coefficient. Independent repetition adds the scores.
The verifier accepts exactly the coefficients through its inclusive cutoff.
-/

public section

open OracleComp OracleSpec Polynomial
open scoped ENNReal

namespace Fischlin

/-- Mass at each possible minimum among t independent uniform b-bit draws, for positive t. -/
@[expose] noncomputable def minimumMass (b t : ℕ) (j : Fin (2 ^ b)) : ℝ≥0∞ :=
  ((↑(2 ^ b - j.val) : ℝ≥0∞) / ↑(2 ^ b)) ^ t -
    ((↑(2 ^ b - (j.val + 1)) : ℝ≥0∞) / ↑(2 ^ b)) ^ t

/-- For a nonempty search, the generating polynomial of the minimum of `t` uniform
`b`-bit scores. The positive challenge count is automatic in the signing experiment. -/
@[expose] noncomputable def scorePolynomial (b t : ℕ) : ℝ≥0∞[X] :=
  (PFunctor.ofArity (fun j : Fin (2 ^ b) => j.val)).countWith (minimumMass b t)

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (ρ b S : ℕ) (M : Type)

private def score {b : ℕ} (x : Option (Chal × Resp × Fin (2 ^ b))) : Fin (2 ^ b) :=
  match x with
  | none => 0
  | some y => y.2.2

private lemma score_ge (pk : Stmt) (sk : Wit) (sc : PrvState) (cs : List Chal)
    (hn : cs ≠ []) (k : ℕ) :
    Pr{let x ← fischlinUnifSearch (b := b) σ pk sk sc cs none}[k ≤ (score x).val] =
      ((↑(2 ^ b - k) : ℝ≥0∞) / ↑(2 ^ b)) ^ cs.length := by
  cases k with
  | zero =>
    have hp : (↑(2 ^ b) : ℝ≥0∞) ≠ 0 := by positivity
    rw [prEvent_eq_one_of_forall_mem_support _ _ (fun _ _ => Nat.zero_le _),
      Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_self hp (by finiteness), one_pow]
  | succ k =>
    rw [← minUnifAux_prEvent_gt_none]
    refine Eq.trans ?_ (fischlinUnifSearch_prEvent_minGt (b := b) σ pk sk sc k cs none)
    apply prEvent_congr_of_support
    intro x hx
    have h := fischlinUnifSearch_isSome (b := b) σ pk sk sc cs none (.inr hn) x hx
    cases x with
    | none => simp at h
    | some y => exact Iff.rfl

private lemma score_eq (pk : Stmt) (sk : Wit) (sc : PrvState) (cs : List Chal)
    (hn : cs ≠ []) (j : Fin (2 ^ b)) :
    Pr{let x ← fischlinUnifSearch (b := b) σ pk sk sc cs none}[score x = j] =
      minimumMass b cs.length j := by
  let p := fischlinUnifSearch (b := b) σ pk sk sc cs none
  unfold minimumMass
  rw [← score_ge σ b pk sk sc cs hn, ← score_ge σ b pk sk sc cs hn]
  refine ENNReal.eq_sub_of_add_eq (prEvent_ne_top _) ?_
  rw [add_comm]
  refine Eq.trans ?_ (prEvent_eq_prEvent_and_add_prEvent_and_not p
    (fun x => j.val ≤ (score x).val) (fun x => j.val + 1 ≤ (score x).val)).symm
  congr 1
  · apply prEvent_congr_of_support
    intro x _
    omega
  · apply prEvent_congr_of_support
    intro x _
    rw [Fin.ext_iff]
    omega

/-- Exact acceptance mass of the key generation, signing and verification experiment for a
perfectly complete underlying protocol. The challenge enumeration is nonempty. -/
theorem acceptance_eq_massThrough [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal]
    [DecidableEq Resp] [FinEnum Chal] [Inhabited Chal] [Inhabited Resp]
    [DecidableEq M] (hc : σ.PerfectlyComplete) (msg : M) :
    (runtime ρ b M).evalDist (do
      let (pk, sk) ←
        (Fischlin (m := OracleComp (unifSpec + fischlinROSpec Stmt Commit Chal Resp ρ b M))
          σ hr ρ b S M).keygen
      let sig ←
        (Fischlin (m := OracleComp (unifSpec + fischlinROSpec Stmt Commit Chal Resp ρ b M))
          σ hr ρ b S M).sign pk sk msg
      (Fischlin (m := OracleComp (unifSpec + fischlinROSpec Stmt Commit Chal Resp ρ b M))
        σ hr ρ b S M).verify pk msg sig) {true}
    = ProbComp.massThrough (scorePolynomial b (FinEnum.card Chal) ^ ρ) S := by
  rw [fischlin_game_eq_model σ hr ρ b S M msg, ← prEvent_eq_evalDist_singleton, modelGame]
  refine bind_mass_of_constant _ _ _ (fun pksk hpksk => ?_)
  obtain ⟨pk, sk⟩ := pksk
  have hrel : rel pk sk = true := hr.gen_sound pk sk hpksk
  simp only
  refine bind_mass_of_constant _ _ _ (fun commits hcommits => ?_)
  simp only [prEvent_norm]
  let draw := fun i : Fin ρ =>
    fischlinUnifSearch (b := b) σ pk sk (commits i).2 (FinEnum.toList Chal) none
  refine Eq.trans (prEvent_congr_of_support (Fin.mOfFn ρ draw) _
    (fun bs => ∑ i, (score (bs i)).val ≤ S) ?_) ?_
  · intro bs hbs
    have hall := search_all_verified σ ρ b hc pk sk hrel commits hcommits bs hbs
    rw [Bool.and_eq_true, decide_eq_true_eq]
    erw [and_iff_right hall]
    have step : (fun (acc : ℕ) (i : Fin ρ) => acc +
        (match bs i with | some (_, _, h) => h.val | none => 0)) =
        (fun acc i => acc + (score (bs i)).val) := by
      funext acc i
      cases bs i <;> rfl
    erw [step, foldl_add_finRange_eq_sum (fun i => (score (bs i)).val)]
  · have h := ProbComp.prEvent_sum_mOfFn ρ draw score Fin.val
      (fun _ => minimumMass b (FinEnum.card Chal))
      (fun i j => by
        simpa [draw, FinEnum.toList] using
          score_eq σ b pk sk (commits i).2 (FinEnum.toList Chal) challenges_nonempty j) S
    simpa [scorePolynomial] using h

end Fischlin
