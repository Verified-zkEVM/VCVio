/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Openings
public import VCVio.Quantum.VC.Proof.Extraction

/-!
# Checked evaluation and extraction measurements

Evaluate the checked interpreter against the shared mixed runtime. The extraction port
measures the actual dependent output at its tuple key. The branch calculations adapt
the extraction and emulated-oracle arguments to a single database.
-/

public section

section

open Matrix
open scoped Kronecker

namespace Quantum.SharedMeasurement

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S)
  (code : TpDCode k Dm Z) (B : QReg)

theorem lossless_mixedExtractRuntime_step (p : (sharedMixedExtSpec X Y k Cm Z).Port) :
    ((E.mixedExtractRuntime ME code).step p).Lossless := by
  cases p with
  | inl p => exact (E.withExtract ME code).coherent.lossless_toRuntime_step p
  | inr x => exact E.classicalRead.lossless_step x

theorem run₂_sharedExtractQuery (tic : SharedTpIC k Cm) :
    (E.mixedExtractRuntime ME code).run₂ .instruments
        (QuantumComp.liftOrdinary (sharedExtractQuery code B tic)) =
      (E.withExtract ME code).coherent.toRuntime.run₂ .instruments
        (sharedExtractQuery code B tic) := by
  unfold QuantumRuntime.run₂ SharedVCOracle.mixedExtractRuntime
  erw [QuantumRuntime.run_liftOrdinary]
  rfl

/-- The readout of the shared extractor always decodes at the queried length. -/
theorem run₂_sharedExtractQuery_branch_none (tic : SharedTpIC k Cm) :
    ((E.mixedExtractRuntime ME code).run₂ .instruments
      (QuantumComp.liftOrdinary (sharedExtractQuery code B tic))).branch none = 0 := by
  classical
  rw [run₂_sharedExtractQuery, sharedExtractQuery, EmulatedOracle.branch_run₂_callBasis]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  split_ifs with h
  · have hb : (E.withExtract ME code).coherent.block () o
        ⟨.inr (), ((tic, 0) : SharedTpIC k Cm × Z)⟩ = 0 := by
      ext d d'
      rw [EmulatedOracle.block_apply]
      obtain ⟨_ | _, m⟩ := o
      · exact EmulatedOracle.coherent_U_apply_of_ne _ Sum.inl_ne_inr _ _ _ _
      · obtain ⟨tic', z⟩ := m
        refine (EmulatedOracle.coherent_U_apply_self _ (Sum.inr ()) _ _ _ _).trans ?_
        refine (sharedExtractUnitary_apply ME code _ _ _ _ d d').trans ?_
        refine (ite_eq_right ?_).trans rfl
        rintro ⟨rfl, rfl, -⟩
        simp [sharedReadExtract] at h
    rw [hb, kronecker_zero, MatrixMap.conj_zero]; rfl
  · rfl

variable [∀ i, DecidableEq (Dm i)]

/-- A successful extraction measures exactly the corresponding fibre on the
shared private register and leaves the held public register untouched. -/
theorem run₂_sharedExtractQuery_branch (tic : SharedTpIC k Cm) (tdm : TpDLen k Dm tic.1) :
    ((E.mixedExtractRuntime ME code).run₂ .instruments
      (QuantumComp.liftOrdinary (sharedExtractQuery code B tic))).branch (some tdm) =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : E.S ↦
        if ME.extract tic D = tdm then 1 else 0) := by
  rw [run₂_sharedExtractQuery, sharedExtractQuery, EmulatedOracle.branch_run₂_callBasis]
  rw [Finset.sum_eq_single (⟨.inr (), ((tic, code.enc ⟨tic.1, tdm⟩) : SharedTpIC k Cm × Z)⟩ :
    Σ i, sharedExtIn X Y k Cm Z i)]
  · simp only [sharedReadExtract, TpDCode.decodeAt_enc, ↓reduceIte]
    congr 2
    ext d d'
    rw [EmulatedOracle.block_apply]
    refine (EmulatedOracle.coherent_U_apply_self _ (Sum.inr ()) _ _ _ _).trans ?_
    refine (sharedExtractUnitary_apply ME code _ _ _ _ d d').trans ?_
    by_cases hd : d = d'
    · subst hd
      refine Eq.trans ?_ (diagonal_apply_eq _ d).symm
      by_cases ht : ME.extract tic d = tdm
      · exact (ite_eq_left ⟨rfl, by rw [zero_add, ht], rfl⟩).trans (ite_eq_left ht).symm
      · refine (ite_eq_right fun h ↦ ht ?_).trans (ite_eq_right ht).symm
        exact (code.enc_mk_inj.mp (h.2.1.trans (zero_add _))).symm
    · exact (ite_eq_right fun h ↦ hd h.2.2).trans (diagonal_apply_ne _ hd).symm
  · rintro ⟨_ | _, m⟩ _ hne
    · simp only [sharedReadExtract, reduceCtorEq, ↓reduceIte]
    · obtain ⟨tic', z⟩ := m
      split_ifs with h
      · have hz : code.enc ⟨tic.1, tdm⟩ = z := code.decodeAt_eq_some_iff.mp h
        have ht : tic' ≠ tic := fun ht ↦ hne (by subst ht hz; rfl)
        have hb : (E.withExtract ME code).coherent.block ()
            ⟨.inr (), ((tic', z) : SharedTpIC k Cm × Z)⟩
            ⟨.inr (), ((tic, 0) : SharedTpIC k Cm × Z)⟩ = 0 := by
          ext d d'
          rw [EmulatedOracle.block_apply]
          refine (EmulatedOracle.coherent_U_apply_self _ (Sum.inr ()) _ _ _ _).trans ?_
          refine (sharedExtractUnitary_apply ME code _ _ _ _ d d').trans ?_
          simp [ht]
        rw [hb, kronecker_zero, MatrixMap.conj_zero]
      · rfl
  · simp

omit [∀ i, DecidableEq (Dm i)] in
/-- Every diagonal predicate implied by the reported extraction outcome fixes
the conditional substate, including all its off-diagonal entries. -/
theorem post_supported_of (tic : SharedTpIC k Cm) (tdm : TpDLen k Dm tic.1)
    (σ : SubState (B × E.S)) (P : E.S → Prop) [DecidablePred P]
    (hP : ∀ D, ME.extract tic D = tdm → P D) :
    let φ := ((E.mixedExtractRuntime ME code).run₂ .instruments
      (QuantumComp.liftOrdinary (sharedExtractQuery code B tic))).post σ (some tdm)
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : E.S ↦
      if P D then 1 else 0) φ.matrix = φ.matrix := by
  classical
  dsimp only
  erw [DSubInstrument.matrix_post, run₂_sharedExtractQuery_branch]
  let Q : Matrix E.S E.S ℂ := diagonal fun D ↦ if P D then 1 else 0
  let F : Matrix E.S E.S ℂ := diagonal fun D ↦ if ME.extract tic D = tdm then 1 else 0
  have hQF : Q * F = F := by
    unfold Q F
    rw [diagonal_mul_diagonal]
    congr 1
    funext D
    by_cases h : ME.extract tic D = tdm
    · simp [h, hP D h]
    · simp [h]
  have hK := (mul_kronecker_mul (1 : Matrix B B ℂ) (1 : Matrix B B ℂ) Q F).symm.trans
    (congrArg₂ (· ⊗ₖ ·) (Matrix.one_mul 1) hQF)
  have hconj := LinearMap.congr_fun
    (MatrixMap.conj_mul ((1 : Matrix B B ℂ) ⊗ₖ Q) ((1 : Matrix B B ℂ) ⊗ₖ F)) σ.matrix
  exact hconj.symm.trans (congrArg (fun M ↦ MatrixMap.conj M σ.matrix) hK)

theorem post_supported (tic : SharedTpIC k Cm) (tdm : TpDLen k Dm tic.1)
    (σ : SubState (B × E.S)) :
    let φ := ((E.mixedExtractRuntime ME code).run₂ .instruments
      (QuantumComp.liftOrdinary (sharedExtractQuery code B tic))).post σ (some tdm)
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun D : E.S ↦
      if ME.extract tic D = tdm then 1 else 0) φ.matrix = φ.matrix :=
  post_supported_of E ME code B tic tdm σ (fun D ↦ ME.extract tic D = tdm) (fun _ h ↦ h)

end Quantum.SharedMeasurement

end

section

open Quantum Matrix OracleComp OracleSpec MerkleTreeHashing
open scoped Kronecker

namespace SharedMerkle.Localized

section SharedChecks

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {Dm : Fin k → Type}

/-- The checked interpreter returns present pure values. -/
@[simp]
theorem sharedRunClassicalChecked_pure {α : Type} (B : QReg) (a : α) :
    sharedRunClassicalChecked (X := X) (Y := Y) (k := k) (Cm := Cm) (Z := Z) B (pure a) =
      QuantumComp₂.pure (some a) := rfl

/-- A checked query returns its optional answer before deciding whether to continue. -/
theorem sharedRunClassicalChecked_query_bind {α : Type} (B : QReg)
    (t : (unifSpec + (X →ₒ Y)).Domain)
    (f : (unifSpec + (X →ₒ Y)).Range t → OracleComp (unifSpec + (X →ₒ Y)) α) :
    sharedRunClassicalChecked (k := k) (Cm := Cm) (Z := Z) B
      (liftM ((unifSpec + (X →ₒ Y)).query t) >>= f) =
      ((sharedCheckedOracleImpl B t).run).bind (fun a ↦
        match a with
        | none => QuantumComp₂.pure none
        | some y => sharedRunClassicalChecked B (f y)) := by
  rw [sharedRunClassicalChecked, simulateQ_bind, simulateQ_spec_query, OptionT.run_bind,
    Option.elimM, QuantumComp₂.bind_eq]
  congr 1
  funext a
  cases a <;> rfl

/-- A checked read is a lossless program, including the missing-answer branch. -/
theorem lossless_sharedCheckedRead (B : QReg) (t : X) :
    (sharedCheckedRead (Y := Y) (k := k) (Cm := Cm) (Z := Z) B t).Lossless .instruments :=
  QuantumComp₂.lossless_bind (QComp.lossless_act (SubInstrument.lossless_relabel _)) fun _ ↦
    QuantumComp₂.lossless_bind (QuantumComp₂.lossless_query _ _ _) fun _ ↦
      QuantumComp₂.lossless_bind (QComp.lossless_act (SubInstrument.lossless_relabel _)) fun _ ↦
        QuantumComp₂.lossless_pure _

/-- Missing answers return a value, so the checked fold preserves losslessness. -/
theorem lossless_sharedRunClassicalChecked {α : Type} (B : QReg)
    (p : OracleComp (unifSpec + (X →ₒ Y)) α) :
    (sharedRunClassicalChecked (k := k) (Cm := Cm) (Z := Z) B p).Lossless .instruments := by
  induction p using OracleComp.inductionOn with
  | pure a => exact QuantumComp₂.lossless_pure _
  | query_bind t f ih =>
    rw [sharedRunClassicalChecked_query_bind]
    apply QuantumComp₂.lossless_bind
    · cases t with
      | inl n =>
        exact QuantumComp₂.lossless_bind (QComp.lossless_coinImpl n) fun _ ↦
          QuantumComp₂.lossless_pure _
      | inr t => exact lossless_sharedCheckedRead B t
    · intro a
      cases a with
      | none => exact QuantumComp₂.lossless_pure _
      | some y => exact ih y

/-- A read restores the trivial public factor around the runtime's read-port step. -/
theorem run₂_sharedCheckedRead_eq (R : QuantumRuntime (sharedMixedExtSpec X Y k Cm Z))
    (B : QReg) (t : X) :
    R.run₂ .instruments (sharedCheckedRead B t) =
      (R.queryStep (A := QReg.of (Unit × B)) (.inr t) B (Equiv.refl _)).reindex
        ((Equiv.uniqueProd B Unit).prodCongr (Equiv.refl R.D))
        ((Equiv.uniqueProd B Unit).prodCongr (Equiv.refl R.D)) := by
  rw [sharedCheckedRead, QuantumRuntime.run₂_act_bind, SubInstrument.frame_relabel]
  trans (SubInstrument.relabel
      ((Equiv.uniqueProd B Unit).prodCongr (Equiv.refl R.D)).symm).bind fun _ ↦
    (R.queryStep (A := QReg.of (Unit × B)) (.inr t) B (Equiv.refl _)).bind fun a ↦
      (SubInstrument.relabel
        ((Equiv.uniqueProd B Unit).prodCongr (Equiv.refl R.D))).bind fun _ ↦
          SubInstrument.pure a
  · refine congrArg (fun f : Unit → SubInstrument ((Unit × B) × R.D) (B × R.D) (Option Y) ↦
      (SubInstrument.relabel ((Equiv.uniqueProd B Unit).prodCongr (Equiv.refl R.D)).symm).bind f) ?_
    funext u
    have hq := R.run₂_query_bind (A := QReg.of (Unit × B)) (B := B)
      .instruments (.inr t) B (Equiv.refl (Unit × B)) (fun a ↦
        QuantumComp₂.bind (QComp.act (SubInstrument.relabel (Equiv.uniqueProd B Unit)))
          fun _ ↦ QuantumComp₂.pure a)
    refine hq.trans ?_
    refine congrArg (fun f : Option Y → SubInstrument ((Unit × B) × R.D) (B × R.D) (Option Y) ↦
      (R.queryStep (A := QReg.of (Unit × B)) (.inr t) B (Equiv.refl _)).bind f) ?_
    funext a
    erw [QuantumRuntime.run₂_act_bind, SubInstrument.frame_relabel]
    exact congrArg (fun f : Unit → SubInstrument (B × R.D) (B × R.D) (Option Y) ↦
      (SubInstrument.relabel ((Equiv.uniqueProd B Unit).prodCongr (Equiv.refl R.D))).bind f)
      (funext fun _ ↦ R.run₂_pure .instruments a)
  · refine DSubInstrument.ext (funext fun a ↦ LinearMap.ext fun ρ ↦ ?_)
    conv_rhs => erw [SubInstrument.branch_reindex_apply]
    erw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
      SubInstrument.relabel_branch_apply, DSubInstrument.branch_bind_bind_unit_ret,
      LinearMap.comp_apply, SubInstrument.relabel_branch_apply]
    rfl

private theorem checked_fold_branch (R : QuantumRuntime (sharedMixedExtSpec X Y k Cm Z))
    (B : QReg) (P : X → Y → Matrix R.D R.D ℂ)
    (K : QueryLog (X →ₒ Y) → Matrix R.D R.D ℂ) (hNil : K [] = 1)
    (hCons : ∀ p ps, K (p :: ps) = K ps * P p.1 p.2)
    (hRead : ∀ x y, (R.run₂ .instruments (sharedCheckedRead B x)).branch (some y) =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ P x y))
    (log : QueryLog (X →ₒ Y)) (acc : Bool) :
    (R.run₂ .instruments (sharedRunClassicalChecked B
      (liftComp (log.foldlM QueryLog.recheckStep acc) (unifSpec + (X →ₒ Y))))).branch
        (some true) =
      if acc then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ K log) else 0 := by
  induction log generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, liftComp_pure, sharedRunClassicalChecked_pure,
      QuantumRuntime.run₂_pure, hNil, one_kronecker_one,
      MatrixMap.conj_one]
    cases acc <;> simp
  | cons p log ih =>
    have hp : sharedRunClassicalChecked (k := k) (Cm := Cm) (Z := Z) B
        (liftComp ((p :: log).foldlM QueryLog.recheckStep acc) (unifSpec + (X →ₒ Y))) =
        (sharedCheckedRead B p.1).bind (fun a ↦ match a with
          | none => QuantumComp₂.pure none
          | some y => sharedRunClassicalChecked B
              (liftComp (log.foldlM QueryLog.recheckStep (acc && decide (y = p.2)))
                (unifSpec + (X →ₒ Y)))) := by
      simp only [List.foldlM_cons, QueryLog.recheckStep, bind_assoc, pure_bind, liftComp_bind,
        liftComp_liftM_query]
      rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query]
      erw [sharedRunClassicalChecked_query_bind]
      simp only [sharedCheckedOracleImpl, QueryImpl.add_apply_inr, OptionT.run_mk]
      congr 1
      funext a
      cases a <;> rfl
    rw [hp, QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_apply_univ,
      Finset.sum_eq_single (some p.2)]
    · rw [ih]
      simp only [decide_true, Bool.and_true]
      cases acc
      · simp
      · simp only [↓reduceIte]
        rw [hRead, ← MatrixMap.conj_mul,
          ← mul_kronecker_mul, Matrix.one_mul, hCons]
    · intro a _ ha
      cases a with
      | none => simp
      | some y => rw [ih]; simp_all
    · simp

variable [AddGroup Z]

/-- The read-port program executes the base oracle's framed projective instrument. -/
theorem run₂_sharedCheckedRead (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) (B : QReg) (t : X) :
    (E.mixedExtractRuntime ME code).run₂ .instruments (sharedCheckedRead B t) =
      E.toEmulatedOracle.read E.classicalRead t B := by
  rw [run₂_sharedCheckedRead_eq]
  rfl

/-- Every actual checked-read branch is conjugation by its answer projector. -/
theorem branch_run₂_sharedCheckedRead (E : SharedVCOracle X Y)
  (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) (B : QReg) (t : X) (a : Option Y) :
    ((E.mixedExtractRuntime ME code).run₂ .instruments (sharedCheckedRead B t)).branch a =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ E.classicalRead.A t a) := by
  rw [run₂_sharedCheckedRead, EmulatedOracle.read_branch]

variable [AddCommGroup Y]

/-- The retained answer of the head read acts first. -/
private theorem compressed_check_cons (p : (_ : X) × Y) (ps : QueryLog (X →ₒ Y)) :
    compressedCheckProjector (p :: ps) =
      compressedCheckProjector ps * sharedReadProjector X Y p.1 (some p.2) := by
  rw [compressedCheckProjector, compressedCheckProjector, sharedReadProjector,
    conj_mul_conj_of_involution _ (compressAll_mul_self X Y)]
  congr 2
  rw [checkProjector, checkProjector, diagonal_mul_diagonal]
  congr 1
  funext D
  simp only [List.forall_mem_cons]
  split_ifs <;> simp_all

variable (ME : SharedMultiExtractor k Cm Dm (Database X Y)) (code : TpDCode k Dm Z)

/-- A complete successful log retains the conjugated consistency projector. -/
theorem branch_shared_fold (B : QReg) (log : QueryLog (X →ₒ Y)) (acc : Bool) :
    (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).run₂ .instruments
      (sharedRunClassicalChecked B (liftComp (log.foldlM QueryLog.recheckStep acc)
        (unifSpec + (X →ₒ Y))))).branch (some true) =
      if acc then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ compressedCheckProjector log)
      else 0 := by
  have hn : compressedCheckProjector ([] : QueryLog (X →ₒ Y)) = 1 := by
    simp [compressedCheckProjector, checkProjector, compressAll_mul_self]
  exact checked_fold_branch ((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code) B
    (fun x y => sharedReadProjector X Y x (some y)) (fun ps => compressedCheckProjector ps)
    hn compressed_check_cons
    (fun x y => branch_run₂_sharedCheckedRead (sharedCompressedVCOracle X Y)
      ME code B x (some y)) log acc

/-- Failed parsing and a missing answer both have zero accepting weight. -/
theorem branch_shared_log (B : QReg) (log : Option (QueryLog (X →ₒ Y))) :
    (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).run₂ .instruments
      (sharedRunClassicalChecked B (liftComp (log.elim (pure false) QueryLog.recheck)
        (unifSpec + (X →ₒ Y))))).branch (some true) =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (compressAll X Y * diagonal (fun D : Database X Y =>
          if log.elim false (QueryLog.agreesWith (.ofFn D)) = true then (1 : ℂ) else 0) *
          compressAll X Y)) := by
  cases log with
  | none =>
    simp only [Option.elim_none, liftComp_pure, sharedRunClassicalChecked_pure,
      QuantumRuntime.run₂_pure]
    rw [SubInstrument.branch_pure_of_ne (by decide)]
    simp [MatrixMap.conj_zero]; rfl
  | some ps =>
    have hP : compressedCheckProjector ps =
        compressAll X Y * diagonal (fun D : Database X Y =>
          if QueryLog.agreesWith (.ofFn D) ps = true then (1 : ℂ) else 0) *
          compressAll X Y := by
      unfold compressedCheckProjector checkProjector
      congr 2
      congr 1
      funext D
      simp only [QueryLog.agreesWith_eq_true_iff, QueryCache.ofFn_apply]
    exact (branch_shared_fold ME code B ps true).trans
      (congrArg (fun P => MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ P)) hP)

end SharedChecks

section Shaped

variable {k plainLen dmax : ℕ} {X Y Msg LeafRole Z : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Msg] [DecidableEq Msg] [Fintype Z] [DecidableEq Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)

private theorem branch_result
    (R : QuantumRuntime (sharedMixedExtSpec X Y k (RoundCm Msg Y plainLen) Z))
    (B : QReg) (i : Fin k) (σ : RoundShape dmax) (cm : RoundCm Msg Y plainLen)
    (ans : PartialVec (roundLenOf plainLen σ) Msg) (pf : RoundPf Y σ) :
    (R.run₂ .instruments
      (shapedCheckAt (roundShapedFamily k plainLen dmax enc role) B i σ cm ans pf)).branch true =
      (R.run₂ .instruments (sharedRunClassicalChecked B
        (liftComp ((roundSchemeAt enc role i σ).check cm ans pf)
          (unifSpec + (X →ₒ Y))))).branch (some true) := by
  unfold shapedCheckAt
  erw [QuantumComp₂.bind_eq, QuantumRuntime.run₂_bind,
    DSubInstrument.branch_bind_apply_univ, Finset.sum_eq_single (some true)]
  · simp; rfl
  · intro a _ ha
    cases a with
    | none => simp
    | some b => cases b <;> simp_all
  · simp

variable [AddGroup Z]
  (ME : SharedMultiExtractor k (RoundCm Msg Y plainLen)
    (ShapedDm (roundShapedFamily k plainLen dmax enc role)) (Database X Y))
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)

/-- The single-round accepting map for either shape. -/
theorem branch_shaped_check (B : QReg) (i : Fin k) (σ : RoundShape dmax)
    (cm : RoundCm Msg Y plainLen) (ans : PartialVec (roundLenOf plainLen σ) Msg)
    (pf : RoundPf Y σ) :
    (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).run₂ .instruments
      (shapedCheckAt (roundShapedFamily k plainLen dmax enc role) B i σ cm ans pf)).branch true =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (compressAll X Y * diagonal (fun D : Database X Y =>
          if roundCheckOn enc role i σ D cm ans pf = true then (1 : ℂ) else 0) *
          compressAll X Y)) := by
  rw [branch_result enc role, oracle_log enc role]
  simp_rw [table_log enc role]
  exact branch_shared_log ME code B _

variable (B : QReg) (W : Finset (Fin k)) (σ : Fin k → RoundShape dmax)
  (cm : Fin k → RoundCm Msg Y plainLen)
  (ans : ∀ i, PartialVec (roundLenOf plainLen (σ i)) Msg)
  (pf : ∀ i, RoundPf Y (σ i))

/-- Sequential checks against the shared database accept on the intersection
of the round projectors conjugated by a single compression. -/
theorem branch_shaped_batch :
    (((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code).run₂ .instruments
      (QComp.allIn W fun i => shapedCheckAt (roundShapedFamily k plainLen dmax enc role)
        B i (σ i) (cm i) (ans i) (pf i))).branch true =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (compressAll X Y * diagonal (fun D : Database X Y =>
          if ∀ i ∈ W, roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true
          then (1 : ℂ) else 0) * compressAll X Y)) := by
  exact branch_run₂_allIn ((sharedCompressedVCOracle X Y).mixedExtractRuntime ME code) W
    (fun i => shapedCheckAt (roundShapedFamily k plainLen dmax enc role)
      B i (σ i) (cm i) (ans i) (pf i))
    (compressAll_mul_self X Y)
    (fun i (D : Database X Y) => roundCheckOn enc role i (σ i) D (cm i) (ans i) (pf i) = true)
    (fun i _ => branch_shaped_check enc role ME code B i (σ i) (cm i) (ans i) (pf i))

omit [AddGroup Z] in
/-- The shared batch returns a Boolean even when a proof fails or a cell is missing. -/
theorem lossless_shaped_batch :
    (QComp.allIn W fun i => shapedCheckAt (Z := Z)
      (roundShapedFamily k plainLen dmax enc role) B i (σ i) (cm i) (ans i) (pf i)).Lossless
        .instruments := by
  apply QComp.lossless_allIn
  intro i _
  unfold shapedCheckAt
  exact QuantumComp₂.lossless_bind (lossless_sharedRunClassicalChecked B _) fun _ =>
    QuantumComp₂.lossless_pure _

end Shaped
end SharedMerkle.Localized

end
