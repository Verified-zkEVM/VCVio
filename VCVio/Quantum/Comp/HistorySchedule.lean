/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryPointBound
import VCVio.Quantum.Comp.StopBeforeQuery

/-!
# Width schedules for adaptive history comparisons

Selected calls advance a zero-based rank. Every branch reaching a rank must
respect its width cap. An unselected call may change the history and the
state without consuming a position in the schedule.
-/

public section

open Matrix IPFunctor
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z
variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg} (select : spec.Port → Bool) (width : spec.Port → ℕ)

/-- On every path that reaches the selected call at rank `n`, that call has width at most `k`.
Shorter paths qualify automatically. -/
@[expose] def RankBound (x : QuantumComp L spec Z A) (n k : ℕ) : Prop :=
  IFreeM.fold (P := QuantumComp.toIPFunctor L spec) (D := fun _ => ℕ → Prop)
    (fun _ _ _ => True)
    (fun _ cmd next => match cmd with
      | .prim o => fun j => ∀ b : L.Outcome o, next (ULift.up b) j
      | .query i _ _ => fun j =>
        if select i && j == 0 then width i ≤ k
        else ∀ r : spec.Result i, next (ULift.up r) (j - (select i).toNat)) x n

@[simp]
theorem rankBound_pure (a : Z A) (n k : ℕ) :
    RankBound select width (QuantumComp.pure a : QuantumComp L spec Z A) n k :=
  True.intro

@[simp]
theorem rankBound_primBind_iff (o : L.Op A)
    (next : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b)) (n k : ℕ) :
    RankBound select width (primBind o next) n k ↔
      ∀ b, RankBound select width (next b) n k :=
  Iff.rfl

@[simp]
theorem rankBound_queryBind_iff (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (next : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E))) (n k : ℕ) :
    RankBound select width (queryBind i E e next) n k ↔
      if select i && n == 0 then width i ≤ k
      else ∀ r, RankBound select width (next r) (n - (select i).toNat) k :=
  Iff.rfl

theorem rankPrefix_zero_of_rankBound (D : QReg)
    (lh : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
    (qh : ∀ i, spec.Result i → H → H)
    (ls : ∀ {B : QReg} (o : L.Op B), H →
      DSubInstrument (B × D) (L.Outcome o) (fun b => L.next o b × D))
    (qs : ∀ {B : QReg} (i : spec.Port) (E : QReg), (B ≃ spec.In i × E) → H →
      SubInstrument (B × D) ((spec.Out i × E) × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (n k : ℕ) (a : QueryArrival spec H)
    (cap : RankBound select width x n k) (bad : ¬ width a.port ≤ k) :
    (rankPrefix D select lh qh ls qs x h n).branch a = 0 := by
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure => simp only [rankPrefix_pure, DSubInstrument.branch_fail, Pi.zero_apply]
  | primBind B o next ih =>
    change ∀ b, RankBound select width (next b) n k at cap
    ext m : 1
    rw [rankPrefix_primBind, DSubInstrument.branch_bind_apply]
    simp only [fun b => ih b (lh o b h) n (cap b), LinearMap.zero_apply, tsum_zero]
  | queryBind B i E e next ih =>
    change (if select i && n == 0 then width i ≤ k
      else ∀ r, RankBound select width (next r) (n - (select i).toNat) k) at cap
    rw [rankPrefix_queryBind]
    split
    · rename_i he
      apply DSubInstrument.branch_ret_of_ne
      intro ha
      subst a
      rw [ite_eq_left he] at cap
      exact bad cap
    · rename_i he
      rw [ite_eq_right he] at cap
      ext m : 1
      rw [DSubInstrument.branch_bind_apply]
      simp only [fun r => ih r (qh i r h) _ (cap r), LinearMap.zero_apply, tsum_zero]

end Quantum.QuantumComp
namespace Quantum.QuantumRuntime

open QuantumComp Hybrid

universe u v u₁ v₁ w z y

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D D' : QReg} (I : L.Interp)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))

variable (select : spec.Port → Bool) (σ' : SubState D')
  (s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i))
  (V : MatrixMap D D')
  (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
    V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
  (F : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D') (spec.In i × D') ℂ)
  (rate : ℝ≥0∞) (width : spec.Port → ℕ)
  (localCost : ∀ h i (ρ : Matrix (spec.In i × D) (spec.In i × D) ℂ), ρ.PosSemidef →
    krausWeight (F h) i (V.amplifyLeft (spec.In i) ρ) ≤
        rate * (width i * ENNReal.ofReal ρ.trace.re))

/-- Sum of the square roots of the rank caps. -/
@[expose] noncomputable def scheduleRoot (k : ℕ → ℕ) (d : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range d, (k n : ℝ≥0∞) ^ (2⁻¹ : ℝ)

include σ hs localCost in
/-- The cost at a selected rank uses only the cap for that rank. -/
theorem rankKrausWeight_le_of_rankBound
    {x : QuantumComp L spec Z A} {n k : ℕ} (cap : RankBound select width x n k)
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    rankKrausWeight I select localHistory queryHistory σ' (s₀ := s') F
      x h (V.amplifyLeft A ρ) n ≤ k * (rate * ENNReal.ofReal ρ.trace.re) := by
  let P := QuantumComp.rankPrefix D select localHistory queryHistory
    (fun o _ => (I o).frame D)
    (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n
  rw [rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum]
  refine le_trans ?_ (mul_le_mul le_rfl (mul_le_mul le_rfl
    (P.isCPTNIFamily.tsum_ofReal_trace_re_le hp) bot_le bot_le) bot_le bot_le)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  have hc := LinearMap.congr_fun (callInput_comp_amplifyLeft a.expose V) (P.branch a ρ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
  have sim := LinearMap.congr_fun
    (rankPrefix_simulation I select localHistory queryHistory σ σ' V hs x h n a) ρ
  simp only [LinearMap.comp_apply] at sim
  dsimp only
  rw [sim, arrivalKrausWeight_eq, hc]
  refine (localCost _ _ _ (posSemidef_callInput _ (P.posSemidef_branch_apply a hp))).trans ?_
  rw [trace_callInput, mul_left_comm]
  by_cases hk : width a.port ≤ k
  · exact mul_le_mul (by exact_mod_cast hk) le_rfl bot_le bot_le
  · have hz : P.branch a = 0 :=
      rankPrefix_zero_of_rankBound select width D localHistory queryHistory _ _ x h n k a cap hk
    simp [hz]

include σ hs in
/-- Adaptive event comparison with independent caps at each selected call. -/
theorem rpow_inv_two_historyEventMass_le_of_schedule
    {t : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D') (spec.In i × D') ℂ}
    (hU : ∀ h i r, (s' h i).branch r = MatrixMap.conj (U h i r))
    (hW : ∀ h i r, (t h i).branch r = MatrixMap.conj (W h i r))
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (price : ∀ h i (m : Matrix (spec.In i × D) (spec.In i × D) ℂ), m.PosSemidef →
      krausWeight (fun i r => U h i r - W h i r) i (V.amplifyLeft (spec.In i) m) ≤
        rate * (width i * ENNReal.ofReal m.trace.re))
    (accept : H × (Σ B, Z B) → Bool)
    {x : QuantumComp L spec Z A} {d : ℕ} {k : ℕ → ℕ}
    (hd : x.IsQueryChargeBound (fun i => (select i).toNat) d)
    (caps : ∀ n, n < d → RankBound select width x n (k n))
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hp : ρ.PosSemidef) (hp' : (V.amplifyLeft A ρ).PosSemidef) :
    let mass (run : ∀ (_ : H) i,
        SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)) :=
      historyEventMass localHistory queryHistory D' (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (run h)).queryStep i E e)
        accept x h (V.amplifyLeft A ρ)
    (mass t) ^ (2⁻¹ : ℝ) ≤ (mass s') ^ (2⁻¹ : ℝ) +
      scheduleRoot k d * (rate * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_historyEventMass_le I select localHistory queryHistory σ'
    hU hW common accept x h hp').trans (add_le_add le_rfl ?_)
  rw [tsum_eq_sum (s := Finset.range d) ?_, scheduleRoot, Finset.sum_mul]
  · refine Finset.sum_le_sum fun n hn => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (rankKrausWeight_le_of_rankBound I localHistory queryHistory
      σ s select σ' s' V hs _ rate width price (caps n (Finset.mem_range.mp hn)) h hp)
      (by norm_num)
  · intro n hn
    rw [rankKrausWeight_eq, QuantumComp.rankPrefix_eq_fail_of_queryChargeBound
      localHistory queryHistory D' _ _ select x h hd (by simpa using hn)]
    simp [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branch_fail, arrivalKrausWeight_eq,
      krausWeight, callInput, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]

end Quantum.QuantumRuntime
