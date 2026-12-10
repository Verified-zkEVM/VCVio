/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.SigningLog
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedTerminal
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.StockBridge
public import VCVio.Quantum.Oracle.Compressed.DecompressedDiagonal
import VCVio.Quantum.Comp.HistoryInvariantMap
import VCVio.Quantum.Comp.HistorySimulation
import VCVio.Quantum.Comp.Simulation

/-!
# The signing log on the projected reference tracks the decompressed database

The projected reference answers direct calls with the compressed oracle behind the good projector
of its targets, and answers a signing request by a basis read of the request's message-digest cell.
A message-digest cell carries no target on a publicly separated setup, so on such a setup both kinds
of step are diagonal on the message-digest cells in the decompressed basis.

Fix a decompressed database `f`. The decompressed-basis projector `messageCellProjector D pk f`
onto the databases that agree with `f` on every message-digest cell commutes, on a publicly
separated setup, with every Kraus operator of the projected reference
(`intertwines_projectedSteps_messageCellProjector`), and a
signing result other than the one read at the raw table of `f` annihilates it
(`projectedSteps_inr_branch_comp_eq_zero`).

Hence, on the leaf state of a stopped wire program run on the projected reference, a decompressed
database whose message cells do not reproduce the leaf's signing log has zero weight
(`readoutDiag_projectedHistoryRun_stopBeforeQuery_eq_zero`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.ForsCoverage
open scoped Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

variable (D : Finset Bytes)

/-- A message-digest cell: the `H_msg` input of some nonce and frame under the public key. -/
@[expose]
def MessageCell (pk : PublicKey) (x : D) : Prop :=
  ∃ nonce frame, x.1 = Hashing.messageInput nonce pk frame

open Classical in
/-- The indicator of the databases that agree with `f` on every message-digest cell. -/
@[expose]
noncomputable def messageCellWeight (pk : PublicKey) (f : Database D DigestBits) :
    Database D DigestBits → ℂ :=
  fun f' => if ∀ x, MessageCell D pk x → f' x = f x then 1 else 0

/-- The decompressed-basis projector onto the databases that agree with `f` on every
message-digest cell. -/
@[expose]
noncomputable def messageCellProjector (pk : PublicKey) (f : Database D DigestBits) :
    Matrix (Database D DigestBits) (Database D DigestBits) ℂ :=
  decompressedDiagonal (messageCellWeight D pk f)

/-- Every database agrees with itself on the message-digest cells. -/
@[simp]
theorem messageCellWeight_self (pk : PublicKey) (f : Database D DigestBits) :
    messageCellWeight D pk f f = 1 := by
  simp [messageCellWeight]

/-! ## One step of the projected reference -/

section steps

variable {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-- **A direct call is diagonal on the message cells.** On a publicly separated setup, the Kraus
operator of a projected direct call commutes with the message-cell projector of every database:
the compressed oracle is diagonal in the decompressed basis, and the good projector acts as the
identity on message-digest cells, which carry no target. -/
theorem commute_projectedDirectKraus_messageCellProjector (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (f : Database D DigestBits) :
    Commute (projectedDirectKraus D address setup served)
      ((1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ
        messageCellProjector D setup.pk f) := by
  classical
  have hφ : ∀ g g' : Database D DigestBits,
      (∀ j, projectedTargets D setup served j = none → g j = g' j) →
        messageCellWeight D setup.pk f g = messageCellWeight D setup.pk f g' := by
    intro g g' hagree
    have hmsg : ∀ x, MessageCell D setup.pk x → g x = g' x := fun x ⟨n, fr, hx⟩ =>
      hagree x (projectedTargets_messageInput D setup separated served x n fr hx)
    simp only [messageCellWeight]
    exact if_congr ⟨fun h x hx => (hmsg x hx).symm.trans (h x hx),
      fun h x hx => (hmsg x hx).trans (h x hx)⟩ rfl rfl
  unfold projectedDirectKraus messageCellProjector
  refine Commute.mul_left ?_ ?_
  · exact AdditiveOracle.commute_overlayCompressedKraus_one_kronecker address _
      (commute_compressedOracle_decompressedDiagonal _)
  · rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
      (commute_goodProjector_decompressedDiagonal _ _ hφ).eq]

/-- **A signing read is diagonal on the message cells.** Each digest branch of the signing read
commutes with the message-cell projector. -/
theorem commute_signBranchKraus_messageCellProjector (pk : PublicKey) (memo : Bytes → Digest)
    (request : Message) (y : DigestBits) (f : Database D DigestBits) :
    Commute (signBranchKraus D pk memo request y)
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ messageCellProjector D pk f) :=
  commute_signBranchKraus_one_kronecker D pk memo request y fun _ _ _ _ => by
    rw [compressedBasisReadBlock_eq_decompressedDiagonal, messageCellProjector]
    exact commute_decompressedDiagonal _ _

/-- The signing result of a request at the raw table of a decompressed database is the signing
branch of the database's digest at the request's message-digest cell. -/
theorem signingResult_databaseBase (setup : Setup) (memo : Bytes → Digest) (request : Message)
    (f : Database D DigestBits) (frame : Bytes) (hf : request.frame = some frame)
    (hD : Hashing.messageInput (memo frame) setup.pk frame ∈ D) :
    signingResult memo setup (databaseBase D f) request =
      signBranch D setup memo request ((f ⟨_, hD⟩).getD 0) := by
  simp only [signingResult, drawSigningDigest_of_frame_eq_some _ _ _ hf, signBranch, hf, signDraw,
    signOut, hD, ite_true, databaseBase]
  rw [rawBase_val D f.lookup ⟨_, hD⟩]
  rfl

/-- **A wrong signing result annihilates the message-cell projector.** The Kraus operator of a
signing result after the message-cell projector of `f` vanishes unless the result is the signing
result at the raw table of `f`. -/
theorem signKraus_mul_messageCellProjector_eq_zero (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (r : SigningResult) (f : Database D DigestBits)
    (hr : r ≠ signingResult memo setup (databaseBase D f) request) :
    signKraus D setup memo request r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ messageCellProjector D setup.pk f) = 0 := by
  classical
  rw [signKraus, Finset.sum_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hy
  swap
  · exact Matrix.zero_mul _
  subst hy
  unfold signBranchKraus
  cases hf : request.frame with
  | none =>
    exfalso
    apply hr
    simp [signBranch, signingResult, drawSigningDigest_of_frame_eq_none _ _ _ hf, hf]
  | some frame =>
    dsimp only
    by_cases hD : Hashing.messageInput (memo frame) setup.pk frame ∈ D
    · rw [dite_eq_left_of_eq_true (eq_true hD)]
      have hne : (f ⟨_, hD⟩).getD 0 ≠ y := by
        intro h
        apply hr
        rw [signingResult_databaseBase D setup memo request f frame hf hD, h]
      rw [← mul_kronecker_mul, Matrix.one_mul, compressedBasisReadBlock_eq_decompressedDiagonal,
        messageCellProjector, decompressedDiagonal_mul]
      have hzero : ((fun g : Database D DigestBits => if (g ⟨_, hD⟩).getD 0 = y then (1 : ℂ)
          else 0) * messageCellWeight D setup.pk f) = 0 := by
        funext g
        simp only [Pi.mul_apply, Pi.zero_apply, messageCellWeight]
        by_cases hg : ∀ x, MessageCell D setup.pk x → g x = f x
        · rw [hg ⟨_, hD⟩ ⟨memo frame, frame, rfl⟩, ite_eq_right hne, zero_mul]
        · rw [ite_eq_right hg, mul_zero]
      rw [hzero]
      simp [decompressedDiagonal]
    · exfalso
      apply hr
      simp only [signBranch, hf, signDraw, signOut, hD, ite_false, signingResult,
        drawSigningDigest_of_frame_eq_some _ _ _ hf, databaseBase, rawBase_of_notMem _ _ hD]

/-- Each signing Kraus operator commutes with the message-cell projector. -/
theorem commute_signKraus_messageCellProjector (setup : Setup) (memo : Bytes → Digest)
    (request : Message) (r : SigningResult) (f : Database D DigestBits) :
    Commute (signKraus D setup memo request r)
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ messageCellProjector D setup.pk f) :=
  commute_signKraus_of_signBranchKraus D setup memo request r fun y =>
    commute_signBranchKraus_messageCellProjector D setup.pk memo request y f

/-- **Every step is diagonal on the message cells.** On a publicly separated setup, every branch
of every step of the projected reference intertwines through conjugation by the message-cell
projector. -/
theorem intertwines_projectedSteps_messageCellProjector (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (served : List HashOutput) (f : Database D DigestBits)
    (i : (referenceSpec X).Port) :
    DSubInstrument.Intertwines
      ((MatrixMap.conj (messageCellProjector D setup.pk f)).amplifyLeft ((referenceSpec X).In i))
      (fun _ => (MatrixMap.conj (messageCellProjector D setup.pk f)).amplifyLeft
        ((referenceSpec X).Out i))
      (projectedSteps D address setup memo served i)
      (projectedSteps D address setup memo served i) := by
  intro r
  rw [projectedSteps_kraus, MatrixMap.amplifyLeft_conj]
  dsimp only
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul]
  congr 1
  cases i with
  | inl u =>
    exact (commute_projectedDirectKraus_messageCellProjector D address setup separated served f).eq
  | inr request =>
    exact (commute_signKraus_messageCellProjector D setup memo request r f).eq

/-- **A disallowed signing result vanishes on the message cells.** A signing result other than the
one read at the raw table of `f` has a zero branch after the message-cell projector of `f`. -/
theorem projectedSteps_inr_branch_comp_eq_zero (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) (f : Database D DigestBits) (request : Message)
    (r : (referenceSpec X).Result (.inr request))
    (hr : r ≠ signingResult memo setup (databaseBase D f) request) :
    (projectedSteps D address setup memo served (.inr request)).branch r ∘ₗ
      (MatrixMap.conj (messageCellProjector D setup.pk f)).amplifyLeft
        ((referenceSpec X).In (.inr request)) = 0 := by
  have h0 := signKraus_mul_messageCellProjector_eq_zero D setup memo request r f hr
  rw [projectedSteps_kraus, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul]
  exact (congrArg MatrixMap.conj h0).trans MatrixMap.conj_zero

end steps

/-! ## The terminal leaf states -/

section terminal

open QuantumGame

variable {B : ℕ} {E : QReg} (address : QuantumGame.Address B → D)

private theorem amplify_eq_zero_of_amplify_unit_eq_zero {S T : Type*}
    {Φ : MatrixMap S T} (h : Φ.amplify Unit = 0) (R : Type*) : Φ.amplify R = 0 := by
  have hΦ : Φ = 0 := by
    refine LinearMap.ext fun ρ => ?_
    have hk := LinearMap.congr_fun h (ρ ⊗ₖ (1 : Matrix Unit Unit ℂ))
    rw [MatrixMap.amplify_kronecker, LinearMap.zero_apply] at hk
    ext s t
    have := congrFun (congrFun hk (s, ())) (t, ())
    simpa using this
  rw [hΦ, MatrixMap.amplify_zero]

/-- **The projected reference forgets disallowed paths on the message cells.** On a publicly
separated setup, if a program satisfies a history postcondition along every path whose signing
responses are read at the raw table of `f`, then every leaf violating it has a zero branch after
the message-cell projector of `f`. -/
theorem projectedHistoryRun_branch_comp_messageCellProjector_eq_zero (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (f : Database D DigestBits) {Z : QReg → Type} {A : QReg}
    (P : List HashOutput → ∀ U, Z U → Prop)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (served : List HashOutput)
    (hx : QuantumComp.HistoryValid (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
      instrumentsAllowed (signingAllowed B setup (databaseBase D f) memo) P x served)
    (b : List HashOutput × (Σ u, Z u)) (hb : ¬ P b.1 b.2.1 b.2.2) :
    (projectedHistoryRun D address setup memo LocalSig.Interp.instruments x served).branch b ∘ₗ
      (MatrixMap.conj (messageCellProjector D setup.pk f)).amplifyLeft A = 0 := by
  classical
  set V := MatrixMap.conj (messageCellProjector D setup.pk f)
  let Db := QReg.of (Database D DigestBits)
  let R : List HashOutput → QuantumRuntime (referenceSpec (QuantumGame.Address B)) :=
    fun h => ⟨Db, SubState.basis Database.empty, projectedSteps D address setup memo h⟩
  have hquery : ∀ {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (h : List HashOutput),
      DSubInstrument.Intertwines (V.amplifyLeft A)
        (fun _ => V.amplifyLeft ((referenceSpec (QuantumGame.Address B)).Out i × E))
        ((R h).queryStep i E e) ((R h).queryStep i E e) := fun i E e h =>
    QuantumRuntime.intertwines_queryStep (R₁ := R h) (R₂ := R h) (V := V)
      (intertwines_projectedSteps_messageCellProjector D address setup separated memo h f i) E e
  have hlocalZero : ∀ {A : QReg} (o : (LocalSig.instruments.{0}).Op A)
      (r : (LocalSig.instruments.{0}).Outcome o) (h : List HashOutput),
      ¬ instrumentsAllowed o r h →
        ((LocalSig.Interp.instruments.{0} o).frame Db).branch r ∘ₗ V.amplifyLeft A = 0 := by
    intro A o r h hr
    have h0 : ((LocalSig.Interp.instruments.{0} o).frame Unit).branch r = 0 := by
      simpa only [instrumentsAllowed, not_not] using hr
    rw [DSubInstrument.branch_frame_apply] at h0 ⊢
    rw [amplify_eq_zero_of_amplify_unit_eq_zero h0, LinearMap.zero_comp]
  have hqueryZero : ∀ {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) r (h : List HashOutput),
      ¬ signingAllowed B setup (databaseBase D f) memo i r h →
        ((R h).queryStep i E e).branch r ∘ₗ V.amplifyLeft A = 0 := by
    intro A i E e r h hr
    cases i with
    | inl u => exact (hr trivial).elim
    | inr request =>
      have h0 := projectedSteps_inr_branch_comp_eq_zero D address setup memo h f request r hr
      refine LinearMap.ext fun M => ?_
      rw [LinearMap.comp_apply, QuantumRuntime.queryStep_branch_apply]
      have hi := LinearMap.congr_fun
        (QuantumRuntime.intertwines_relabel_queryEquivIn (R := Database D DigestBits)
          (S := Database D DigestBits) V e ()) M
      simp only [LinearMap.comp_apply] at hi
      change _ = (0 : Matrix _ _ ℂ)
      erw [hi]
      have h1 := LinearMap.congr_fun (congrArg (fun Φ => MatrixMap.amplify Φ E) h0)
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn e Db)).branch () M)
      simp only [MatrixMap.amplify_comp, MatrixMap.amplify_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] at h1
      rw [DSubInstrument.branch_frame_apply]
      erw [h1]
      exact map_zero _
  rw [projectedHistoryRun, QuantumRuntime.runWithRuntimeHistory_eq]
  exact QuantumComp.runWithHistory_branch_comp_eq_zero_of_historyValid (fun _ _ h => h)
    (referenceLedger (QuantumGame.Address B)) instrumentsAllowed
    (signingAllowed B setup (databaseBase D f) memo) Db V
    (fun o _ => (LocalSig.Interp.instruments o).frame Db) (fun i E e h => (R h).queryStep i E e)
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft _ V) hquery hlocalZero hqueryZero
    P x served hx b hb

/-- **The projected reference is diagonal on the message cells.** On a publicly separated setup,
the leaf instrument of every program on the projected reference intertwines through conjugation by
the message-cell projector of every database. -/
theorem intertwines_projectedHistoryRun_messageCellProjector (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (f : Database D DigestBits) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (served : List HashOutput) :
    DSubInstrument.Intertwines
      ((MatrixMap.conj (messageCellProjector D setup.pk f)).amplifyLeft A)
      (fun b : List HashOutput × (Σ u, Z u) =>
        (MatrixMap.conj (messageCellProjector D setup.pk f)).amplifyLeft b.2.1)
      (projectedHistoryRun D address setup memo LocalSig.Interp.instruments x served)
      (projectedHistoryRun D address setup memo LocalSig.Interp.instruments x served) := by
  set V := MatrixMap.conj (messageCellProjector D setup.pk f)
  let Db := QReg.of (Database D DigestBits)
  let R : List HashOutput → QuantumRuntime (referenceSpec (QuantumGame.Address B)) :=
    fun h => ⟨Db, SubState.basis Database.empty, projectedSteps D address setup memo h⟩
  have hquery : ∀ {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (h : List HashOutput),
      DSubInstrument.Intertwines (V.amplifyLeft A)
        (fun _ => V.amplifyLeft ((referenceSpec (QuantumGame.Address B)).Out i × E))
        ((R h).queryStep i E e) ((R h).queryStep i E e) := fun i E e h =>
    QuantumRuntime.intertwines_queryStep (R₁ := R h) (R₂ := R h) (V := V)
      (intertwines_projectedSteps_messageCellProjector D address setup separated memo h f i) E e
  rw [projectedHistoryRun, QuantumRuntime.runWithRuntimeHistory_eq]
  refine QuantumComp.intertwines_runWithHistory (D₁ := Db) (D₂ := Db) _ _ V ?_ ?_ x served
  · exact fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft _ V
  · exact hquery

/-- **The signing log tracks the decompressed database.** On a publicly separated setup, run the
wire program of `p` on the projected reference from the empty ledger, stopped before the queries
selected by `stop`. At an ordinary leaf whose signing log the final ledger does not track over the
raw table of a decompressed database `f`, the leaf state gives `f` zero weight. -/
theorem readoutDiag_projectedHistoryRun_stopBeforeQuery_eq_zero (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (p : Program B E)
    (stop : (referenceSpec (QuantumGame.Address B)).Port → List HashOutput → Bool)
    (ρ : Matrix (QReg.of (Workspace B E) × Database D DigestBits)
      (QReg.of (Workspace B E) × Database D DigestBits) ℂ)
    (h : List HashOutput) (U : QReg) (w : StockLeaf B E U) (f : Database D DigestBits)
    (bad : ¬ SigningLogTracks setup (databaseBase D f) memo w.2.2 h) :
    readoutDiag ((projectedHistoryRun D address setup memo LocalSig.Interp.instruments
      ((wireProgram p []).stopBeforeQuery (fun _ _ h => h)
        (referenceLedger (QuantumGame.Address B)) stop []) []).branch (h, ⟨U, .inl w⟩) ρ) f =
      0 := by
  classical
  have valid := QuantumComp.historyValid_stopBeforeQuery _ _ _ _ stop _ _ _
    (historyValid_wireProgram (setup := setup) (base := databaseBase D f) (memo := memo) p []
      (signingLogTracks_empty setup (databaseBase D f) memo))
  have hzero := projectedHistoryRun_branch_comp_messageCellProjector_eq_zero D address setup
    separated memo f _ _ [] valid (h, ⟨U, .inl w⟩) bad
  have hcomm := intertwines_projectedHistoryRun_messageCellProjector D address setup separated
    memo f ((wireProgram p []).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger (QuantumGame.Address B)) stop []) [] (h, ⟨U, .inl w⟩)
  have hV := LinearMap.congr_fun hcomm ρ
  have h0 := LinearMap.congr_fun hzero ρ
  rw [LinearMap.comp_apply] at h0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h0, LinearMap.zero_apply] at hV
  have hscale := readoutDiag_conj_decompressedDiagonal (A := U)
    (messageCellWeight D setup.pk f) ((projectedHistoryRun D address setup memo
      LocalSig.Interp.instruments ((wireProgram p []).stopBeforeQuery (fun _ _ h => h)
        (referenceLedger (QuantumGame.Address B)) stop []) []).branch (h, ⟨U, .inl w⟩) ρ) f
  rw [← messageCellProjector, ← MatrixMap.amplifyLeft_conj, ← hV, messageCellWeight_self,
    map_one, one_mul] at hscale
  rw [← hscale]
  simp [readoutDiag]

end terminal

end SLHDSA.SHAKE128s.CanonicalOverlay
