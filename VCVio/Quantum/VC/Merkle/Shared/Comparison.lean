/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Extraction
public import VCVio.Quantum.VC.Proof.CheckerComparison

/-!
# Comparing two batches of shaped checks

Keep the extraction outcome between the two batches and compare the retained branches
on a clean database. This specializes the checker distance and comparison bounds to
dependent messages and trapdoors on one table.
-/

public section

section

open Quantum Matrix OracleSpec MerkleTreeHashing
open scoped Matrix.Norms.L2Operator Kronecker

namespace SharedMerkle.Localized

variable {X Y LeafRole Msg : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq Msg]
  (enc : QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
  (W : Finset (Fin k)) (σ : Fin k → RoundShape dmax) (cm : Fin k → RoundCm Msg Y plainLen)
  (ans : ∀ i, PartialVec (roundLenOf plainLen (σ i)) Msg) (pf : ∀ i, RoundPf Y (σ i))

/-- Simultaneous acceptance of a batch on the partial table. -/
noncomputable def partialBatch : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal (fun D : Database X Y =>
    if ∀ i ∈ W, roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true
    then (1 : ℂ) else 0)

/-- Acceptance of the same batch under compressed checked reads. -/
noncomputable def filledBatchShared : Matrix (Database X Y) (Database X Y) ℂ :=
  compressAll X Y * partialBatch enc role W σ cm ans pf * compressAll X Y

theorem norm_partialBatch_le_one :
    ‖partialBatch enc role W σ cm ans pf‖ ≤ 1 := by
  rw [partialBatch, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro D
  split_ifs <;> norm_num

variable [Nonempty Y]

theorem norm_filledBatchShared_le_one :
    ‖filledBatchShared enc role W σ cm ans pf‖ ≤ 1 := by
  have hC : (compressAll X Y)ᴴ * compressAll X Y = 1 := by
    rw [conjTranspose_compressAll, compressAll_mul_self]
  unfold filledBatchShared
  conv_lhs => arg 1; arg 2; rw [← conjTranspose_compressAll X Y]
  exact (l2_opNorm_mul_mul_conjTranspose_le hC _).trans
    (norm_partialBatch_le_one enc role W σ cm ans pf)

/-- One batch, with no well-formedness or consistency assumption. -/
theorem shaped_distance_sq :
    ‖filledBatchShared enc role W σ cm ans pf - partialBatch enc role W σ cm ans pf‖ ^ 2 ≤
      2 * (((∑ i ∈ W, (ans i).dom.card) * (dmax + 1) : ℕ) : ℝ) / Fintype.card Y := by
  rcases shaped_pass_log enc role W σ cm ans pf with hz | ⟨L, hP, hlen⟩
  · change partialBatch enc role W σ cm ans pf = 0 at hz
    rw [filledBatchShared, hz, Matrix.mul_zero, Matrix.zero_mul, sub_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hcells : (loggedCells L).card ≤ (∑ i ∈ W, (ans i).dom.card) * (dmax + 1) := by
      refine (card_loggedCells_le_length L).trans ?_
      rw [hlen, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      cases h : roundPairs enc role i (σ i) (cm i) (ans i) (pf i) with
      | none => simp
      | some l => exact offline_budget enc role i (σ i) (cm i) (ans i) (pf i) l h
    change partialBatch enc role W σ cm ans pf = checkProjector Y L at hP
    rw [filledBatchShared, hP, ← compressedCheckProjector]
    refine (l2_opNorm_compressedCheckProjector_sub_sq_le L).trans ?_
    gcongr

/-- The same squared distance after adjoining the reference register. -/
theorem shaped_reference_sq (B : QReg) :
    ‖(1 : Matrix B B ℂ) ⊗ₖ filledBatchShared enc role W σ cm ans pf -
      (1 : Matrix B B ℂ) ⊗ₖ partialBatch enc role W σ cm ans pf‖ ^ 2 ≤
      2 * (((∑ i ∈ W, (ans i).dom.card) * (dmax + 1) : ℕ) : ℝ) / Fintype.card Y := by
  have he : (1 : Matrix B B ℂ) ⊗ₖ filledBatchShared enc role W σ cm ans pf -
      (1 : Matrix B B ℂ) ⊗ₖ partialBatch enc role W σ cm ans pf =
      (1 : Matrix B B ℂ) ⊗ₖ
        (filledBatchShared enc role W σ cm ans pf - partialBatch enc role W σ cm ans pf) := by
    ext a b
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  have hswap : ∀ M : Matrix (Database X Y) (Database X Y) ℂ,
      (1 : Matrix B B ℂ) ⊗ₖ M = (M ⊗ₖ (1 : Matrix B B ℂ)).submatrix
        (Equiv.prodComm B _) (Equiv.prodComm B _) := by
    intro M
    ext a b
    exact mul_comm _ _
  rw [he, hswap, Quantum.l2_opNorm_submatrix_equiv]
  refine le_trans ?_ (shaped_distance_sq enc role W σ cm ans pf)
  exact pow_le_pow_left₀ (norm_nonneg _) (Quantum.l2_opNorm_kronecker_one_le _) 2

private theorem two_distances {u v : ℝ} {a b q N : ℕ}
    (hu : u ^ 2 ≤ 2 * (a : ℝ) / N) (hv : v ^ 2 ≤ 2 * (b : ℝ) / N) (hq : a + b ≤ q) :
    u + v ≤ 2 * Real.sqrt ((q : ℝ) / N) := by
  have hsum : u ^ 2 + v ^ 2 ≤ 2 * ((q : ℝ) / N) := by
    calc
      _ ≤ 2 * (a : ℝ) / N + 2 * (b : ℝ) / N := add_le_add hu hv
      _ = 2 * (((a : ℝ) + b) / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity)) (by norm_num)
  have hs := Real.sq_sqrt (show 0 ≤ (q : ℝ) / N by positivity)
  nlinarith [sq_nonneg (u - v), Real.sqrt_nonneg ((q : ℝ) / N)]

/-- Complementary batches together use at most one path budget per opened position. -/
theorem shaped_distances (B : QReg) (qs : ℕ) (hq : ∑ i, (ans i).dom.card ≤ qs) :
    let Δ := fun V => ‖(1 : Matrix B B ℂ) ⊗ₖ filledBatchShared enc role V σ cm ans pf -
      (1 : Matrix B B ℂ) ⊗ₖ partialBatch enc role V σ cm ans pf‖
    Δ W + Δ Wᶜ ≤ 2 * Real.sqrt (((qs * (dmax + 1) : ℕ) : ℝ) / Fintype.card Y) := by
  refine two_distances (shaped_reference_sq enc role W σ cm ans pf B)
    (shaped_reference_sq enc role Wᶜ σ cm ans pf B) ?_
  rw [← Nat.add_mul, Finset.sum_add_sum_compl]
  exact Nat.mul_le_mul_right _ hq

end SharedMerkle.Localized

end

section

open Quantum OracleSpec MerkleTreeHashing Matrix
open scoped ENNReal Kronecker
universe u v
namespace SharedMerkle.Localized
variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)

local notation "F" => roundShapedFamily k plainLen dmax enc role

/-- An opening claim for this shape-dependent round family. -/
abbrev Claim := ShapedOpeningClaim k (RoundCm Msg Y plainLen) Msg (Fin plainLen → Msg)
  Stmt (RoundShape dmax) F rule.toShapedRule

/-- Apply the original validity test at position zero of a full opening claim. -/
@[expose]
def ivCheck (hk : 1 ≤ k) (c : Claim enc role rule) :=
  ivValid hk c.stmt? (c.cm ⟨0, hk⟩) (rule.toShapedRule.atFull c.stmt? c.cm ⟨0, hk⟩)
    (c.ans ⟨0, hk⟩)

omit [Fintype X] [Fintype Msg] in
theorem mismatch_agrees {spec : QuantumOracleSpec.{u, v}} (B : QReg) (i : Fin k)
    (σ : RoundShape dmax) (m : PartialVec (roundLenOf plainLen σ) Msg)
    (td : RoundTd Y σ) (ans : PartialVec (roundLenOf plainLen σ) Msg) (pf : RoundPf Y σ)
    (ha : PartialVec.Agrees m ans)
    (ho : (roundSchemeAt enc role i σ).opening ans.dom td = pf) :
    shapedMismatchAt (spec := spec) F B i σ ⟨σ, m, td⟩ ans pf = QuantumComp₂.pure false := by
  unfold shapedMismatchAt
  erw [dite_eq_left rfl]
  change (QuantumComp₂.pure ((roundSchemeAt enc role i σ).opening ans.dom td) :
    QComp spec B B (RoundPf Y σ)).bind _ = _
  erw [QuantumComp₂.pure_bind]
  congr 1
  rw [decide_eq_false_iff_not]
  exact fun h => h.elim (fun hh => hh ha) (fun hh => hh ho)

theorem clean_finish (hiv : RoundIVSound enc role rule ivValid)
    (hk : 1 ≤ k) (qs : ℕ) (c : Claim enc role rule) (B : QReg)
    (D : Database X Y) (hD : D.CollisionFree)
    (ha : ∀ i, roundCheckOn enc role i (rule.toShapedRule.atFull c.stmt? c.cm i)
      D (c.cm i) (c.ans i) (c.pf i) = true)
    (hv : ivCheck enc role rule ivValid hk c = true) :
    shapedOfflineFinish (Z := Z) (ivCheck enc role rule ivValid) hk qs c B
      (true, some ((multiExtract enc role (localizeIV enc rule)).extract
        (SharedTpIC.full hk c.cm) D),
      true) = QuantumComp₂.pure false := by
  let tdm := (multiExtract enc role (localizeIV enc rule)).extract (SharedTpIC.full hk c.cm) D
  let spec := sharedMixedExtSpec X Y k (RoundCm Msg Y plainLen) Z
  have h (i : Fin k) : shapedMismatchAt (spec := spec) F B i
      (rule.toShapedRule.atFull c.stmt? c.cm i) (tdm i) (c.ans i) (c.pf i) =
      QuantumComp₂.pure false := by
    obtain ⟨m, td, he, hag, hop⟩ := full_binding enc role rule hk D hD ivValid hiv c.stmt?
      c.cm c.ans c.pf hv ha i
    unfold tdm
    rw [he]
    exact mismatch_agrees enc role B i _ _ _ _ _ hag hop
  have hm : shapedAnyMismatch (spec := spec) B c tdm = QuantumComp₂.pure false := by
    unfold shapedAnyMismatch
    rw [funext h, piPure B (fun _ : Fin k => false), QuantumComp₂.pure_bind]
    simp
  change (shapedAnyMismatch (spec := spec) B c tdm).bind _ = _
  rw [hm, QuantumComp₂.pure_bind]
  simp

theorem impossible_finish
    (code : TpDCode k (ShapedDm F) Z)
    (hk : 1 ≤ k) (qs : ℕ) (c : Claim enc role rule) (B : QReg)
    (tdm : TpDLen k (ShapedDm F) (TupleLen.full hk))
    (hn : ¬ (ivCheck enc role rule ivValid hk c = true ∧ ∑ i, (c.ans i).dom.card ≤ qs)) :
    (((sharedCompressedVCOracle X Y).mixedExtractRuntime (multiExtract enc role
      (localizeIV enc rule)) code).run₂ .instruments
      (shapedOfflineFinish (Z := Z) (ivCheck enc role rule ivValid) hk qs c B
      (true, some tdm, true))).branch true = 0 := by
  unfold shapedOfflineFinish
  dsimp only
  rw [QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_apply_univ]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [QuantumRuntime.run₂_pure, SubInstrument.branch_pure_of_ne, LinearMap.zero_comp]
  intro h
  rw [eq_comm, Bool.and_eq_true, Bool.and_eq_true] at h
  exact hn ⟨h.1.1, of_decide_eq_true h.2⟩

end SharedMerkle.Localized

end

section

open Quantum Matrix
open scoped ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder
namespace SharedMerkle.Localized

/-- A successful finish on an ideal, doubly accepted label is supported on bad
states. The real experiment uses two other contractions, one on each side
of the measured label. Their errors add at the level of amplitudes. -/
theorem retained_bound {S L : Type} [Fintype S] [DecidableEq S] [DecidableEq L]
    (B : QReg) (p q g : S → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred g]
    (f : S → L) (Φ : L → MatrixMap (B × S) (B × S))
    (hΦ : ∀ l, (Φ l).IsCP) (ht : ∀ l, (Φ l).IsTNI)
    (hz : ∀ s, p s → q s → g s → Φ (f s) = 0)
    (U V : Matrix (B × S) (B × S) ℂ) (hV : ‖V‖ ≤ 1)
    {ρ : Matrix (B × S) (B × S) ℂ} (hρ : ρ.PosSemidef) :
    let A := (1 : Matrix B B ℂ) ⊗ₖ diagonal fun s => if p s then (1 : ℂ) else 0
    let D := (1 : Matrix B B ℂ) ⊗ₖ diagonal fun s => if q s then (1 : ℂ) else 0
    let G := (1 : Matrix B B ℂ) ⊗ₖ diagonal fun s => if g s then (1 : ℂ) else 0
    let T := fun l => (1 : Matrix B B ℂ) ⊗ₖ diagonal fun s => if f s = l then (1 : ℂ) else 0
    (∑' l, ENNReal.ofReal ((Φ l) (MatrixMap.conj (V * T l * U) ρ)).trace.re) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (MatrixMap.conj (1 - G) ρ).trace.re ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (‖U - A‖ ^ 2) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (‖V - D‖ ^ 2) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  classical
  intro A D G T
  let K := fun l => D * T l * A
  have hT : MatrixMap.IsCPTNIFamily (fun l => MatrixMap.conj (T l)) := by
    have he : ∀ l, T l = diagonal (fun b : B × S =>
        if True ∧ f b.2 = l then (1 : ℂ) else 0) := by
      intro l
      simp only [T, ← diagonal_one, diagonal_kronecker_diagonal, one_mul, true_and]
    simp_rw [he]
    exact MatrixMap.accepted_label_isCPTNIFamily (fun _ : B × S => True) (fun b => f b.2)
  have he (l) : K l = diagonal (fun b : B × S =>
      if (p b.2 ∧ q b.2) ∧ f b.2 = l then (1 : ℂ) else 0) := by
    simp only [K, A, D, T, ← diagonal_one, diagonal_kronecker_diagonal, one_mul,
      diagonal_mul_diagonal]
    congr 1
    funext b
    by_cases hp : p b.2 <;> by_cases hq : q b.2 <;> by_cases hf : f b.2 = l <;> simp [hp, hq, hf]
  have hK : MatrixMap.IsCPTNIFamily (fun l => MatrixMap.conj (K l)) := by
    simp_rw [he]
    exact MatrixMap.accepted_label_isCPTNIFamily (fun b : B × S => p b.2 ∧ q b.2) (fun b => f b.2)
  have hzero (l) : Φ l ∘ₗ MatrixMap.conj (K l * G) = 0 := by
    by_cases h : ∃ s, p s ∧ q s ∧ g s ∧ f s = l
    · obtain ⟨s, hp, hq, hg, rfl⟩ := h
      rw [hz s hp hq hg, LinearMap.zero_comp]
    have h0 : K l * G = 0 := by
      simp only [he, G, ← diagonal_one, diagonal_kronecker_diagonal, one_mul, diagonal_mul_diagonal]
      rw [← diagonal_zero]
      congr 1
      funext b
      split_ifs with hp hg
      · exact (h ⟨b.2, hp.1.1, hp.1.2, hg, hp.2⟩).elim
      all_goals simp
    rw [h0, MatrixMap.conj_zero, LinearMap.comp_zero]
  have hb := MatrixMap.finish_sum_le_complement Φ hΦ ht K hK G hzero hρ
  have hA : ‖A‖ ≤ 1 := by
    refine (l2_opNorm_one_kronecker_le _).trans ?_
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro s
    split_ifs <;> norm_num
  have hd := MatrixMap.measured_two_batches_distance_le T hT U V A D hV hA hρ
  have hh := MatrixMap.finish_comparison Φ hΦ ht hρ (fun l => V * T l * U) K
  have hbound := hh.trans (add_le_add
    (ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 2⁻¹)) hd)
  simpa only [add_assoc] using hbound

end SharedMerkle.Localized

end

section

open Quantum Matrix MeasureTheory MerkleTreeHashing
open scoped ENNReal Kronecker

namespace SharedMerkle.Localized

/-- Extraction fibres form a trace-nonincreasing family, even when there are
infinitely many possible decommitments. -/
theorem extract_isCPTNIFamily {k : ℕ} {Cm : Type} {Dm : Fin k → Type}
    {S : Type*} [Fintype S] [DecidableEq S] [∀ i, DecidableEq (Dm i)]
    (ME : SharedMultiExtractor k Cm Dm S) (tic : SharedTpIC k Cm) (B : QReg) :
    MatrixMap.IsCPTNIFamily (fun tdm : TpDLen k Dm tic.1 ↦
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : S ↦
        if ME.extract tic D = tdm then 1 else 0)) := by
  simpa only [true_and, ← diagonal_one, diagonal_kronecker_diagonal, one_mul] using
    (MatrixMap.accepted_label_isCPTNIFamily
      (fun _ : B × S ↦ True) (fun b ↦ ME.extract tic b.2))

/-- Record the three results before running the final decision. Its true
branch can have weight only on tuples of the form (true, some t, true). -/
private theorem retained_weight {spec : QuantumOracleSpec.{0, 0}} {T : Type} {B : QReg}
    (R : QuantumRuntime spec) (first : QComp spec B B Bool)
    (extract : QComp spec B B (Option T)) (last : QComp spec B B Bool)
    (finish : Bool × Option T × Bool → QComp spec B B Bool)
    (ρ : SubState (B × R.D))
    (A : Matrix (B × R.D) (B × R.D) ℂ)
    (P : T → Matrix (B × R.D) (B × R.D) ℂ)
    (C : Matrix (B × R.D) (B × R.D) ℂ)
    (ha : (R.run₂ .instruments first).branch true = MatrixMap.conj A)
    (hp : ∀ t, (R.run₂ .instruments extract).branch (some t) = MatrixMap.conj (P t))
    (hc : (R.run₂ .instruments last).branch true = MatrixMap.conj C)
    (hz : ∀ r, (¬ ∃ t, r = (true, some t, true)) →
      (R.run₂ .instruments (finish r)).branch true = 0) :
    (R.run₂ .instruments (first.bind fun a ↦ extract.bind fun t ↦
      last.bind fun b ↦ finish (a, t, b))).outcomeMeasure ρ {true} =
      ∑' t, ENNReal.ofReal (((R.run₂ .instruments (finish (true, some t, true))).branch true)
        (MatrixMap.conj (C * P t * A) ρ.matrix)).trace.re := by
  classical
  let front := first.bind fun a ↦
    (extract.bind fun t ↦ last.map fun b ↦ (t, b)).map fun r ↦ (a, r)
  have seq : (first.bind fun a ↦ extract.bind fun t ↦
      last.bind fun b ↦ finish (a, t, b)) = front.bind finish := by
    simp only [front, QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc,
      QuantumComp₂.pure_bind]
  have branch (t : T) : (R.run₂ .instruments front).branch (true, some t, true) =
      MatrixMap.conj (C * P t * A) := by
    have h₁ := R.run₂_bind_record .instruments first
      (fun _ ↦ extract.bind fun d ↦ last.map (fun b ↦ (d, b))) true (some t, true)
    have h₂ := R.run₂_bind_record .instruments extract (fun _ ↦ last) (some t) true
    refine h₁.trans ?_
    rw [h₂, ha, hp, hc, MatrixMap.conj_mul, MatrixMap.conj_mul]
  rw [seq, QuantumRuntime.run₂_bind]
  erw [DSubInstrument.outcomeMeasure_bind,
    Measure.sum_apply _ (measurableSet_singleton true)]
  simp only [DSubInstrument.outcomeMeasure_apply_singleton]
  let f := fun r ↦ ENNReal.ofReal (((R.run₂ .instruments (finish r)).branch true)
    (((R.run₂ .instruments front).branch r) ρ.matrix)).trace.re
  let g := fun t : T ↦ (true, some t, true)
  have hg : Function.Injective g := by
    intro a b h
    exact Option.some.inj (congrArg (fun r ↦ r.2.1) h)
  have hs : Function.support f ⊆ Set.range g := by
    intro r hr
    by_contra hn
    have he := hz r (by simpa only [Set.mem_range, g, eq_comm] using hn)
    exact hr (by simp [f, he])
  change (∑' r, f r) = _
  rw [← hg.tsum_eq hs]
  exact tsum_congr fun t ↦ by simp only [f, g, branch]

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Msg] [DecidableEq Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (ivAccept : ∀ (_hk : 1 ≤ k),
    ShapedOpeningClaim k (RoundCm Msg Y plainLen) Msg (Fin plainLen → Msg) Stmt
      (RoundShape dmax) (roundShapedFamily k plainLen dmax enc role) rule.toShapedRule → Bool)
  (ME : SharedMultiExtractor k (RoundCm Msg Y plainLen)
    (ShapedDm (roundShapedFamily k plainLen dmax enc role)) (Database X Y))
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)
  (hk : 1 ≤ k) (qs : ℕ)
  (c : ShapedOpeningClaim k (RoundCm Msg Y plainLen) Msg (Fin plainLen → Msg) Stmt
    (RoundShape dmax) (roundShapedFamily k plainLen dmax enc role) rule.toShapedRule)
  (B : QReg) (ρ : SubState (B × Database X Y))

private theorem finish_reject
    (r : Bool × Option (TpDLen k (ShapedDm (roundShapedFamily k plainLen dmax enc role))
      (TupleLen.full hk)) × Bool)
    (hr : ¬ ∃ tdm, r = (true, some tdm, true) ∧ ∑ i, (c.ans i).dom.card ≤ qs) :
    (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).run₂ .instruments
      (shapedOfflineFinish ivAccept hk qs c B r)).branch true = 0 := by
  rcases r with ⟨a, v, b⟩
  cases v with
  | none =>
    simp only [shapedOfflineFinish, QuantumRuntime.run₂_pure,
      SubInstrument.branch_pure_of_ne (by decide : true ≠ false)]
  | some tdm =>
    ext M : 1
    rw [shapedOfflineFinish, QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_apply]
    simp only [LinearMap.zero_apply]
    refine (tsum_congr fun mm ↦ ?_).trans tsum_zero
    by_cases hq : ∑ i, (c.ans i).dom.card ≤ qs
    · have hb : a = false ∨ b = false := by
        cases a <;> cases b <;> simp_all
      rcases hb with rfl | rfl <;> simp [QuantumRuntime.run₂_pure]
    · simp [hq, QuantumRuntime.run₂_pure]

/-- Exact P4 mismatch weight, retaining the extracted tuple and its own
finishing instrument. The first batch acts before extraction and the complement
after it. No commutation of either batch with extraction is used. -/
theorem offline_weight :
    let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime ME code
    let σ := rule.toShapedRule.atFull c.stmt? c.cm
    let Q := fun W ↦ (1 : Matrix B B ℂ) ⊗ₖ filledBatchShared enc role W σ c.cm c.ans c.pf
    (R.run₂ .instruments (shapedOfflineChallenger (roundShapedFamily k plainLen dmax enc role)
      rule.toShapedRule ivAccept code hk qs c B)).outcomeMeasure ρ {true} =
      ∑' tdm : TpDLen k (ShapedDm (roundShapedFamily k plainLen dmax enc role))
        (SharedTpIC.full hk c.cm).1, ENNReal.ofReal (((R.run₂ .instruments
        (shapedOfflineFinish ivAccept hk qs c B (true, some tdm, true))).branch true)
        (MatrixMap.conj (Q c.Wᶜ * ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : Database X Y ↦
          if ME.extract (SharedTpIC.full hk c.cm) D = tdm then 1 else 0) * Q c.W)
          ρ.matrix)).trace.re := by
  let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime ME code
  let σ := rule.toShapedRule.atFull c.stmt? c.cm
  let Q := fun W ↦ (1 : Matrix B B ℂ) ⊗ₖ filledBatchShared enc role W σ c.cm c.ans c.pf
  let tic := SharedTpIC.full hk c.cm
  let T := fun tdm : TpDLen k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) tic.1 ↦
    (1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : Database X Y ↦
      if ME.extract tic D = tdm then 1 else 0
  let check := fun W ↦ shapedCheckAllIn (Z := Z)
    (roundShapedFamily k plainLen dmax enc role) B W σ c.cm c.ans c.pf
  let extract : QComp (sharedMixedExtSpec X Y k (RoundCm Msg Y plainLen) Z) B B _ :=
    QuantumComp.liftOrdinary (sharedExtractQuery code B tic)
  refine retained_weight R (check c.W) extract (check c.Wᶜ)
    (shapedOfflineFinish ivAccept hk qs c B) ρ (Q c.W) T (Q c.Wᶜ) ?_ ?_ ?_ ?_
  · exact branch_shaped_batch enc role ME code B c.W σ c.cm c.ans c.pf
  · exact SharedMeasurement.run₂_sharedExtractQuery_branch
      (sharedCompressedVCOracle X Y) ME code B tic
  · exact branch_shaped_batch enc role ME code B c.Wᶜ σ c.cm c.ans c.pf
  · intro r hr
    exact finish_reject enc role rule ivAccept ME code hk qs c B r
      (fun ⟨t, h, _⟩ ↦ hr ⟨t, h⟩)

theorem offline_over_budget (hq : ¬ ∑ i, (c.ans i).dom.card ≤ qs) :
    let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime ME code
    (R.run₂ .instruments (shapedOfflineChallenger (roundShapedFamily k plainLen dmax enc role)
      rule.toShapedRule ivAccept code hk qs c B)).outcomeMeasure ρ {true} = 0 := by
  dsimp only
  erw [offline_weight enc role rule ivAccept ME code hk qs c B ρ]
  refine (tsum_congr fun tdm ↦ ?_).trans tsum_zero
  have hz := finish_reject enc role rule ivAccept ME code hk qs c B (true, some tdm, true)
    (fun ⟨_, _, h⟩ ↦ hq h)
  erw [hz]
  simp

end SharedMerkle.Localized

end

section

open Quantum OracleSpec MerkleTreeHashing Matrix
open scoped ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder

namespace SharedMerkle.Localized

theorem add_distance {N q : ℕ} (hN : 0 < N) (a b c d : ℝ≥0∞)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : x + y ≤ 2 * Real.sqrt ((q : ℝ) / N))
    (hh : a ≤ b + (ENNReal.ofReal (x ^ 2) * c) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (y ^ 2) * c) ^ (2⁻¹ : ℝ))
    (he : d = 4 * ((q : ℝ≥0∞) / N) * c) : a ≤ b + d ^ (2⁻¹ : ℝ) := by
  have hs (x : ℝ) (hx : 0 ≤ x) :
      (ENNReal.ofReal (x ^ 2) * c) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal x * c ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_inv_two, Real.sqrt_sq hx]
  rw [add_assoc, hs _ hx, hs _ hy, ← add_mul, ← ENNReal.ofReal_add hx hy] at hh
  refine hh.trans (add_le_add le_rfl
    ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans_eq ?_))
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_natCast (n := q),
    ← ENNReal.ofReal_natCast (n := N), ← ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_rpow_inv_two, ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_inv_two, Real.sqrt_sq (by norm_num)]

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)
  (hiv : RoundIVSound enc role rule ivValid)
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)

open scoped Classical in
include hiv in
theorem shaped_amplitude (hk : 1 ≤ k) (qs : ℕ) (c : Claim enc role rule)
    (B : QReg) (ρ : SubState (B × Database X Y)) :
    let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime
      (multiExtract enc role (localizeIV enc rule)) code
    ((R.run₂ .instruments (shapedOfflineChallenger
      (roundShapedFamily k plainLen dmax enc role) rule.toShapedRule
      (ivCheck enc role rule ivValid) code hk qs c B)).outcomeMeasure ρ {true}) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (diagonal fun D : Database X Y => if D.CollisionFree then (0 : ℂ) else 1))
        ρ.matrix).trace.re ^ (2⁻¹ : ℝ) +
      (4 * (((qs * (dmax + 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) *
        ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) := by
  let ME := multiExtract enc role (localizeIV enc rule)
  let iv := ivCheck enc role rule ivValid
  let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime ME code
  dsimp only
  by_cases hq : ∑ i, (c.ans i).dom.card ≤ qs
  · let σ := rule.toShapedRule.atFull c.stmt? c.cm
    let P := fun (W : Finset (Fin k)) (D : Database X Y) =>
      ∀ i ∈ W, roundCheckOn enc role i (σ i) D (c.cm i) (c.ans i) (c.pf i) = true
    let Q := fun W => (1 : Matrix B B ℂ) ⊗ₖ filledBatchShared enc role W σ c.cm c.ans c.pf
    let Φ := fun l => (R.run₂ .instruments
      (shapedOfflineFinish iv hk qs c B (true, some l, true))).branch true
    have hz (D : Database X Y) (h₁ : P c.W D) (h₂ : P c.Wᶜ D) (hD : D.CollisionFree) :
        Φ (ME.extract (SharedTpIC.full hk c.cm) D) = 0 := by
      by_cases hv : iv hk c = true
      · have ha (i : Fin k) : roundCheckOn enc role i (σ i) D (c.cm i)
            (c.ans i) (c.pf i) = true := by
          by_cases hi : i ∈ c.W
          · exact h₁ i hi
          · exact h₂ i (Finset.mem_compl.mpr hi)
        unfold Φ
        erw [clean_finish enc role rule ivValid hiv hk qs c B D hD ha hv,
          QuantumRuntime.run₂_pure, SubInstrument.branch_pure_of_ne (by decide)]
      · exact impossible_finish enc role rule ivValid code hk qs c B _ (fun h => hv h.1)
    have hb := retained_bound B (P c.W) (P c.Wᶜ) (fun D : Database X Y => D.CollisionFree)
      (ME.extract (SharedTpIC.full hk c.cm)) Φ
      (fun l => (R.run₂ .instruments (shapedOfflineFinish iv hk qs c B
        (true, some l, true))).isCP_branch true)
      (fun l => (R.run₂ .instruments (shapedOfflineFinish iv hk qs c B
        (true, some l, true))).isCPTNIFamily.isTNI true)
      hz (Q c.W) (Q c.Wᶜ) ((l2_opNorm_one_kronecker_le _).trans
        (norm_filledBatchShared_le_one enc role c.Wᶜ σ c.cm c.ans c.pf)) ρ.posSemidef
    have hd := shaped_distances enc role c.W σ c.cm c.ans c.pf B qs hq
    have he : (1 : Matrix (B × Database X Y) _ ℂ) -
        (1 : Matrix B B ℂ) ⊗ₖ (diagonal fun D : Database X Y =>
          if D.CollisionFree then (1 : ℂ) else 0) =
        (1 : Matrix B B ℂ) ⊗ₖ (diagonal fun D : Database X Y =>
          if D.CollisionFree then (0 : ℂ) else 1) := by
      rw [← one_kronecker_one]
      ext a b
      simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp_all only [mul_one, mul_zero, sub_self, sub_zero]
    dsimp only at hb hd
    rw [he] at hb
    rw [offline_weight enc role rule iv ME code hk qs c B ρ]
    exact add_distance Fintype.card_pos _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) hd hb rfl
  · rw [offline_over_budget enc role rule iv ME code hk qs c B ρ hq,
      ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

end SharedMerkle.Localized

end
