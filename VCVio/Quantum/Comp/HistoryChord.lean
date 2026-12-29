/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryEventHybrid
public import VCVio.Quantum.Foundations.AffineChord

/-!
# Block chords of a history hybrid

Two lossless families of history-dependent query instruments run the same lossless program
from the same density matrix. Their single Kraus operators `U` and `W` agree on unselected ports.
Write `P s` for the probability that the run against `s` reaches a winning leaf. The point
`(√(P s), √(1 - P s))` lies on the unit circle in the first quadrant.

For each selected rank of the reference run, take the square root of the Kraus weight of `U - W`.
The square of their sum bounds the squared distance between the two points.
`Quantum.QuantumRuntime.blockChord` groups the shared leaf budget of
`Quantum.QuantumRuntime.historyLeafChord` by the winning predicate (`Quantum.binaryChord`).
`Quantum.QuantumRuntime.blockChord_ofReal_le` is the same bound in `ℝ≥0∞`, with no finiteness
hypothesis on the rank sum.

For trace-decreasing runs, `Quantum.QuantumRuntime.blockChord_subprob_le` keeps
the actual losing mass. A bound on missing reference mass is enough to use
`Quantum.QuantumRuntime.historyEventMass_le_of_reject_of_loss` without changing either run.

Losslessness enters because `1 - P s` is the losing probability only when the leaves carry the
whole trace. A lossless program run against lossless instruments is lossless
(`Quantum.QuantumRuntime.lossless_runWithRuntimeHistory`), and spreads exactly the trace of its
input over its leaves (`Quantum.QuantumRuntime.tsum_ofReal_trace_runWithRuntimeHistory`).
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum

/-- Mass of the class of leaves reporting a given bit. -/
@[expose] noncomputable def bitMass {B : Type*} (report : B → Bool) (p : B → ℝ≥0∞) (i : Bool) :=
  ∑' b, if report b = i then p b else 0

/-- Grouping leaves by a common binary observation preserves a shared error budget. -/
theorem binaryChord {B : Type*} (report : B → Bool) (p q d : B → ℝ≥0∞)
    (hp : ∀ b, p b ^ (2⁻¹ : ℝ) ≤ q b ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ))
    (hq : ∀ b, q b ^ (2⁻¹ : ℝ) ≤ p b ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) :
    let gap := fun i =>
      let x := bitMass report p i ^ (2⁻¹ : ℝ)
      let y := bitMass report q i ^ (2⁻¹ : ℝ)
      max (x - y) (y - x)
    gap false ^ 2 + gap true ^ 2 ≤ ∑' b, d b := by
  intro gap
  have group (a c : B → ℝ≥0∞)
      (h : ∀ b, a b ^ (2⁻¹ : ℝ) ≤ c b ^ (2⁻¹ : ℝ) + d b ^ (2⁻¹ : ℝ)) (i : Bool) :
      bitMass report a i ^ (2⁻¹ : ℝ) - bitMass report c i ^ (2⁻¹ : ℝ) ≤
        bitMass report d i ^ (2⁻¹ : ℝ) := by
    rw [tsub_le_iff_right, add_comm]
    apply rpow_inv_two_tsum_le_of_le_add
    intro b
    by_cases hb : report b = i
    · simpa only [ite_eq_left hb] using h b
    · simp [hb]
  have bound (i : Bool) : gap i ^ 2 ≤ bitMass report d i := by
    have h : gap i ≤ bitMass report d i ^ (2⁻¹ : ℝ) :=
      max_le (group p q hp i) (group q p hq i)
    refine (pow_le_pow_left' h 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast]
    simp only [Nat.cast_ofNat, rpow_inv_two_rpow_two]
  refine (add_le_add (bound false) (bound true)).trans_eq ?_
  rw [bitMass, bitMass, ← tsum_add]
  exact tsum_congr fun b => by cases report b <;> simp

end Quantum

namespace Quantum.QuantumRuntime

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (σ : SubState D)
  {s₀ s₁ : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
  {U W : ∀ (_ : H) i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
  (hU : ∀ h i r, (s₀ h i).branch r = MatrixMap.conj (U h i r))
  (hW : ∀ h i r, (s₁ h i).branch r = MatrixMap.conj (W h i r))

/-- A lossless program run against lossless history-dependent query instruments is lossless. -/
theorem lossless_runWithRuntimeHistory
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (hs : ∀ h i, (s h i).Lossless) {x : QuantumComp L spec Z A} (hx : x.Lossless I) (h : H) :
    (runWithRuntimeHistory I localHistory queryHistory σ s x h).Lossless := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure _ y =>
    rw [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_pure_eq]
    exact DSubInstrument.lossless_ret _ _
  | primBind _ o k ih =>
    rw [QuantumComp.lossless_primBind_iff] at hx
    rw [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_primBind]
    refine (hx.1.frame D).bind fun b => ?_
    simpa only [runWithRuntimeHistory_eq] using ih b (hx.2 b) (localHistory o b h)
  | queryBind _ i E e k ih =>
    rw [QuantumComp.lossless_queryBind_iff] at hx
    rw [runWithRuntimeHistory_eq, QuantumComp.runWithHistory_queryBind]
    refine DSubInstrument.Lossless.bind
      ((QuantumRuntime.mk D σ (s h)).lossless_queryStep (hs h i) E e) fun r => ?_
    simpa only [runWithRuntimeHistory_eq] using ih r (hx r) (queryHistory i r h)

/-- A lossless run from a positive semidefinite matrix spreads exactly its trace over the leaves. -/
theorem tsum_ofReal_trace_runWithRuntimeHistory
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    (hs : ∀ h i, (s h i).Lossless) {x : QuantumComp L spec Z A} (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    ∑' b, ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re) =
      ENNReal.ofReal ρ.trace.re := by
  set R := runWithRuntimeHistory I localHistory queryHistory σ s x h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => R.trace_re_branch_apply_nonneg b hρ)
    (R.isCPTNIFamily.summable_trace_re_apply hρ), ← R.isCPTNIFamily.re_tsum_trace_apply,
    (lossless_runWithRuntimeHistory I localHistory queryHistory σ hs hx h).tsum_trace_eq]

/-- The squared gap between two finite reals, as the square of the larger truncated difference. -/
private theorem ofReal_sub_toReal_sq {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    ENNReal.ofReal ((p.toReal - q.toReal) ^ 2) = max (p - q) (q - p) ^ 2 := by
  rcases le_total p q with h | h
  · rw [tsub_eq_zero_of_le h, max_eq_right zero_le, ← neg_sub, neg_sq,
      ← ENNReal.toReal_sub_of_le h hq, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hq)]
  · rw [tsub_eq_zero_of_le h, max_eq_left zero_le, ← ENNReal.toReal_sub_of_le h hp,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hp)]

/-- Acceptance and rejection masses of a possibly trace-decreasing run. Missing trace
contributes to neither outcome. -/
@[expose] noncomputable def historyBitMass
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ)
    (win : H × (Σ B, Z B) → Bool) : Bool → ℝ≥0∞ :=
  bitMass win fun b => ENNReal.ofReal
    (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)

/-- Grouping leaves by the winning bit accounts for all surviving trace. -/
theorem historyBitMass_add
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ)
    (win : H × (Σ B, Z B) → Bool) :
    historyBitMass I localHistory queryHistory σ s x h ρ win false +
      historyBitMass I localHistory queryHistory σ s x h ρ win true =
    ∑' b, ENNReal.ofReal
      (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re) := by
  unfold historyBitMass bitMass
  rw [← tsum_add]
  exact tsum_congr fun b => by cases win b <;> simp

/-- The two reported masses together have at most the initial trace. -/
theorem historyBitMass_add_le
    (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (win : H × (Σ B, Z B) → Bool) :
    historyBitMass I localHistory queryHistory σ s x h ρ win false +
      historyBitMass I localHistory queryHistory σ s x h ρ win true ≤
        ENNReal.ofReal ρ.trace.re := by
  rw [historyBitMass_add]
  let R := runWithRuntimeHistory I localHistory queryHistory σ s x h
  exact R.isCPTNIFamily.tsum_ofReal_trace_re_le hρ

include hU hW in
/-- Assume the Kraus operators U and W agree on unselected calls, and fix a positive semidefinite
input. Either run may lose trace. For each run, let p(b) be the mass of the leaves where the
winning predicate takes the value b. The squared distance between the points
(√p(false), √p(true)) of the two runs is at most the square of the sum of √wₙ. Here wₙ is the
Kraus weight of U − W at selected rank n in the reference run. -/
theorem blockChord_subprob_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (win : H × (Σ B, Z B) → Bool) :
    let p := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) (b : Bool) =>
      (historyBitMass I localHistory queryHistory σ s x h ρ win b).toReal
    ENNReal.ofReal ((√(p s₀ false) - √(p s₁ false)) ^ 2 + (√(p s₀ true) - √(p s₁ true)) ^ 2) ≤
      (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 := by
  intro p
  have leaf := historyLeafChord I select localHistory queryHistory σ hU hW common x h hρ
  dsimp only at leaf
  obtain ⟨d, hd₀, hd₁, hd⟩ := leaf
  set mass := fun (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) b =>
    ENNReal.ofReal
      (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
  have chord := binaryChord win (mass s₀) (mass s₁) d hd₀ hd₁
  dsimp only at chord
  have finite (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (flag : Bool) : bitMass win (mass s) flag ≠ ⊤ := by
    have ht := historyBitMass_add_le I localHistory queryHistory σ s x h hρ win
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ ht)
    cases flag
    · exact le_self_add
    · exact le_add_self
  have sqrt_eq (t : ℝ≥0∞) : √t.toReal = (t ^ (2⁻¹ : ℝ)).toReal := by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div]
  have root_ne_top (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (flag : Bool) : bitMass win (mass s) flag ^ (2⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (finite s flag)
  dsimp only [p, historyBitMass]
  rw [sqrt_eq, sqrt_eq, sqrt_eq, sqrt_eq, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ofReal_sub_toReal_sq (root_ne_top s₀ false) (root_ne_top s₁ false),
    ofReal_sub_toReal_sq (root_ne_top s₀ true) (root_ne_top s₁ true)]
  refine chord.trans ?_
  calc ∑' b, d b = ((∑' b, d b) ^ (2⁻¹ : ℝ)) ^ 2 := by
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_inv_two_rpow_two]
    _ ≤ _ := pow_le_pow_left' hd 2

include hU hW in
/-- Let the program and both runtimes be lossless on a positive semidefinite input of trace one.
Assume the Kraus operators U and W agree on unselected calls. For event probability P, associate
the point (√P, √(1 − P)) to each run. The squared distance between the points is at most
the square of the sum of √wₙ. Here wₙ is the Kraus weight of U − W at selected rank n
in the reference run. The sum may be infinite. -/
theorem blockChord_ofReal_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (lossless₀ : ∀ h i, (s₀ h i).Lossless) (lossless₁ : ∀ h i, (s₁ h i).Lossless)
    (x : QuantumComp L spec Z A) (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (win : H × (Σ B, Z B) → Bool) :
    let P := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
      (∑' b, if win b then ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
        else 0).toReal
    ENNReal.ofReal ((√(1 - P s₀) - √(1 - P s₁)) ^ 2 + (√(P s₀) - √(P s₁)) ^ 2) ≤
      (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 := by
  intro P
  have lose (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i))
      (hs : ∀ h i, (s h i).Lossless) :
      1 - P s = (historyBitMass I localHistory queryHistory σ s x h ρ win false).toReal := by
    have total := (historyBitMass_add I localHistory queryHistory σ s x h ρ win).trans
      ((tsum_ofReal_trace_runWithRuntimeHistory I localHistory queryHistory σ hs hx h hρ).trans
        (by simp [hρ1] : ENNReal.ofReal ρ.trace.re = 1))
    have finite := ne_top_of_le_ne_top ENNReal.one_ne_top total.le
    have e := congrArg ENNReal.toReal total
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp finite).1 (ENNReal.add_ne_top.mp finite).2,
      ENNReal.toReal_one] at e
    exact sub_eq_of_eq_add e.symm
  rw [lose s₀ lossless₀, lose s₁ lossless₁]
  exact blockChord_subprob_le I select localHistory queryHistory σ hU hW common x h hρ win

include hU hW in
/-- For a finite sum of square roots of Kraus weights, its square bounds the squared distance
between the two event points. This is the real version of `blockChord_ofReal_le`. -/
theorem blockChord
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (lossless₀ : ∀ h i, (s₀ h i).Lossless) (lossless₁ : ∀ h i, (s₁ h i).Lossless)
    (x : QuantumComp L spec Z A) (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (win : H × (Σ B, Z B) → Bool)
    (hfin : ∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
      (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ) ≠ ⊤) :
    let P := fun (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
      (∑' b, if win b then ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
        else 0).toReal
    (√(1 - P s₀) - √(1 - P s₁)) ^ 2 + (√(P s₀) - √(P s₁)) ^ 2 ≤
      (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
        (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)).toReal ^ 2 := by
  intro P
  have bound := blockChord_ofReal_le I select localHistory queryHistory σ hU hW common lossless₀
    lossless₁ x hx h hρ hρ1 win
  rw [← ENNReal.toReal_pow, ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.pow_ne_top hfin)]
  exact bound

/-- If a reference event never occurs, a squared chord budget `c` gives the
bound `c - c² / 4` up to `c = 2` and the bound `1` above it. -/
theorem le_of_chord_zero {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : (1 - √(1 - p)) ^ 2 + (√p) ^ 2 ≤ c) :
    p ≤ 1 - (1 - min 1 (c / 2)) ^ 2 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hp')
  have h : 1 - min 1 (c / 2) ≤ √(1 - p) := by
    rw [Real.sq_sqrt hp] at hd
    rcases le_total 1 (c / 2) with hc | hc
    · rw [min_eq_left hc, sub_self]
      exact Real.sqrt_nonneg _
    · rw [min_eq_right hc]
      linarith
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left 1 (c / 2))) h 2
  linarith

/-- The chord inequality (√a − √b)² + p ≤ c gives p ≤ c. If the reference retains rejecting
mass a ≥ 1 − loss and b + p ≤ 1, then p ≤ min(c, loss + 1 − (1 − t)²), where
t = min(1, max(0, c − loss) / 2). -/
theorem le_of_chord_loss {p a b c loss : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b + p ≤ 1)
    (hl : 0 ≤ loss) (survive : 1 - loss ≤ a)
    (hd : (√a - √b) ^ 2 + p ≤ c) :
    p ≤ min c (loss + (1 - (1 - min 1 (max 0 (c - loss) / 2)) ^ 2)) := by
  refine le_min (by linarith [sq_nonneg (√a - √b)]) ?_
  rcases le_total p loss with h | h
  · have hu : 0 ≤ min 1 (max 0 (c - loss) / 2) := by positivity
    have hv := min_le_left (1 : ℝ) (max 0 (c - loss) / 2)
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hv)]
  have ht : p - loss ≤ 1 := by linarith
  have gap : 1 - √(1 - (p - loss)) ≤ √a - √b := by
    have hba : √b ≤ √a := Real.sqrt_le_sqrt (by linarith)
    have hsum : √a + √b ≤ 1 + √(1 - (p - loss)) :=
      add_le_add (by simpa using Real.sqrt_le_sqrt ha') (Real.sqrt_le_sqrt (by linarith))
    apply le_of_mul_le_mul_right _ (show 0 < 1 + √(1 - (p - loss)) by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba))
    nlinarith only [survive, hb', Real.sq_sqrt ha, Real.sq_sqrt hb,
      Real.sq_sqrt (sub_nonneg.mpr ht)]
  have hz : √(1 - (p - loss)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - (p - loss) ≤ 1 by linarith)
  rw [← sub_le_iff_le_add']
  apply le_of_chord_zero (sub_nonneg.mpr h) ht
  rw [Real.sq_sqrt (sub_nonneg.mpr h)]
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr hz) gap 2, le_max_right 0 (c - loss)]

include hU hW in
/-- Compare a general event on two trace-decreasing histories. The survival
allowance is relative to the actual input trace. Each term scales with that
trace when the caller scales the rank and loss budgets accordingly.
Choose `t > w⁻¹` to obtain an upper bound on actual acceptance. -/
theorem historyEventMass_affine_le
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (win : H × (Σ B, Z B) → Bool) {c loss t w : ℝ}
    (ht : 1 ≤ t) (hw : 0 < w) (hc : 0 ≤ c)
    (cost : (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
      (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 ≤ ENNReal.ofReal c)
    (survive : ρ.trace.re - loss ≤
      (∑' b, ENNReal.ofReal
      ((runWithRuntimeHistory I localHistory queryHistory σ s₀ x h).branch b ρ).trace.re).toReal) :
    let mass (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :=
      QuantumComp.historyEventMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) win x h ρ
    (t - w⁻¹) * (mass s₁).toReal ≤ c + (w - t⁻¹) * (mass s₀).toReal +
      (1 - t⁻¹) * loss + (t + t⁻¹ - 2) * ρ.trace.re := by
  intro mass
  let p := fun (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
    historyBitMass I localHistory queryHistory σ s x h ρ win
  have repr (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :
      mass s = p s true := by
    dsimp only [mass, p, historyBitMass, bitMass]
    rw [QuantumComp.historyEventMass_eq_branchWeight,
      DSubInstrument.branchWeight_eq_tsum, runWithRuntimeHistory_eq]
  have total (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :
      (p s false).toReal + (p s true).toReal = (p s false + p s true).toReal ∧
        (p s false).toReal + (p s true).toReal ≤ ρ.trace.re := by
    have le := historyBitMass_add_le I localHistory queryHistory σ s x h hρ win
    have fin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le)
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
    rw [ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_ofReal hρ.trace_re_nonneg] at he
    exact ⟨(ENNReal.toReal_add fin.1 fin.2).symm, he⟩
  rw [repr, repr]
  rw [← historyBitMass_add I localHistory queryHistory σ s₀ x h ρ win] at survive
  have gap := (blockChord_subprob_le I select localHistory queryHistory σ hU hW common
    x h hρ win).trans cost
  refine affine_chord_le_of_mass ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (total s₁).2 ?_
    ((ENNReal.ofReal_le_ofReal_iff hc).mp gap) ht hw
  rw [(total s₀).1]
  exact (total s₁).2.trans (sub_le_iff_le_add.mp survive)

include hU hW in
/-- Bound a winning event using the surviving mass of a rejecting reference.
The program and both runtimes may lose trace. The cost uses their original
Kraus operators, with no comparison of added failure branches. -/
theorem historyEventMass_le_of_reject_of_loss
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re ≤ 1)
    (win : H × (Σ B, Z B) → Bool) {c loss : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ loss)
    (cost : (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
      (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 ≤ ENNReal.ofReal c)
    (survive : 1 - loss ≤
      (∑' b, ENNReal.ofReal
      ((runWithRuntimeHistory I localHistory queryHistory σ s₀ x h).branch b ρ).trace.re).toReal) :
    let mass (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :=
      QuantumComp.historyEventMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) win x h ρ
    mass s₀ = 0 → mass s₁ ≤
      ENNReal.ofReal (min c (loss + (1 - (1 - min 1 (max 0 (c - loss) / 2)) ^ 2))) := by
  intro mass reject
  let p := fun (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) =>
    historyBitMass I localHistory queryHistory σ s x h ρ win
  have repr (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :
      mass s = p s true := by
    dsimp only [mass, p, historyBitMass, bitMass]
    rw [QuantumComp.historyEventMass_eq_branchWeight,
      DSubInstrument.branchWeight_eq_tsum, runWithRuntimeHistory_eq]
  have total (s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :
      p s false + p s true ≤ 1 :=
    (historyBitMass_add_le I localHistory queryHistory σ s x h hρ win).trans
      (by simpa using ENNReal.ofReal_le_ofReal hρ1)
  rw [repr] at reject ⊢
  rw [← historyBitMass_add I localHistory queryHistory σ s₀ x h ρ win] at survive
  change 1 - loss ≤ (p s₀ false + p s₀ true).toReal at survive
  rw [reject, add_zero] at survive
  have fin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top (total s₁))
  have ha := ENNReal.toReal_mono ENNReal.one_ne_top (le_self_add.trans (total s₀))
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top (total s₁)
  rw [ENNReal.toReal_one] at ha
  rw [ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_one] at hb
  have gap := (blockChord_subprob_le I select localHistory queryHistory σ hU hW common
    x h hρ win).trans cost
  change ENNReal.ofReal ((√(p s₀ false).toReal - √(p s₁ false).toReal) ^ 2 +
    (√(p s₀ true).toReal - √(p s₁ true).toReal) ^ 2) ≤ _ at gap
  rw [reject, ENNReal.toReal_zero, Real.sqrt_zero, zero_sub, neg_sq,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff hc] at gap
  exact (ENNReal.ofReal_toReal fin.2).symm.le.trans (ENNReal.ofReal_le_ofReal
    (le_of_chord_loss ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ha hb hl survive gap))

include hU hW in
/-- Bound an event that the reference runtime rejects. The squared cost `c` covers the
sum of root Kraus weights squared. Both runs must preserve the full input trace. -/
theorem historyEventMass_le_of_reject
    (common : ∀ h i r, select i = false → U h i r = W h i r)
    (lossless₀ : ∀ h i, (s₀ h i).Lossless) (lossless₁ : ∀ h i, (s₁ h i).Lossless)
    (x : QuantumComp L spec Z A) (hx : x.Lossless I) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (win : H × (Σ B, Z B) → Bool) {c : ℝ} (hc : 0 ≤ c)
    (cost : (∑' n, rankKrausWeight I select localHistory queryHistory σ (s₀ := s₀)
      (fun h i r => U h i r - W h i r) x h ρ n ^ (2⁻¹ : ℝ)) ^ 2 ≤ ENNReal.ofReal c) :
    let mass (s : ∀ (_ : H) i,
        SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :=
      QuantumComp.historyEventMass localHistory queryHistory D (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) win x h ρ
    mass s₀ = 0 → mass s₁ ≤ ENNReal.ofReal (1 - (1 - min 1 (c / 2)) ^ 2) := by
  intro mass reject
  have repr (s : ∀ (_ : H) i,
      SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)) :
      mass s = ∑' b, if win b then ENNReal.ofReal
        (((runWithRuntimeHistory I localHistory queryHistory σ s x h).branch b ρ).trace.re)
        else 0 := by
    dsimp only [mass]
    rw [QuantumComp.historyEventMass_eq_branchWeight,
      DSubInstrument.branchWeight_eq_tsum, runWithRuntimeHistory_eq]
  have hp : mass s₁ ≤ 1 := by
    rw [repr]
    refine le_trans ?_ ((tsum_ofReal_trace_runWithRuntimeHistory I localHistory queryHistory σ
      lossless₁ hx h hρ).trans_le (by simp [hρ1]))
    apply tsum_le_tsum
    intro b
    cases hw : win b <;> simp [hw]
  have gap := (blockChord_ofReal_le I select localHistory queryHistory σ hU hW common
    lossless₀ lossless₁ x hx h hρ hρ1 win).trans cost
  dsimp only at gap
  rw [← repr, ← repr, reject, ENNReal.toReal_zero, sub_zero, Real.sqrt_one,
    Real.sqrt_zero, zero_sub, neg_sq, ENNReal.ofReal_le_ofReal_iff hc] at gap
  have hp' : (mass s₁).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_of_chord_zero ENNReal.toReal_nonneg hp' gap))

end Quantum.QuantumRuntime
