/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef
public import QuantumFoundations.MatrixMap.Comparison
public import QuantumFoundations.MatrixMap.Kraus
public import QuantumFoundations.Oracle.Basis
public import QuantumFoundations.Oracle.Unitary
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import VCVio.CryptoFoundations.VectorCommitment.NonadaptiveCheck
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Oracle.ClassicalRead
public import VCVio.Quantum.Oracle.Compressed.Basic
public import VCVio.Quantum.Oracle.Compressed.CheckedRead
public import VCVio.Quantum.Oracle.Compressed.Oracle
public import VCVio.Quantum.Oracle.Emulated
public import VCVio.Quantum.Oracle.Model
public import VCVio.Quantum.VC.Compressed
public import VCVio.Quantum.VC.MultiExtractable
public import VCVio.Quantum.VC.MultiExtractor
public import VCVio.Quantum.VC.Tuples
public import VCVio.Quantum.VC.Unitaries

/-!
# Shared-oracle multi-extractability without oracle indices

This module defines the shared-database variant of post-quantum multi-extractable vector
commitments (cf. Chiesa, Di, Hu and Zheng, ePrint 2025/2166, §7, Definition 7.3), adapted to the
single-oracle regime analyzed in Aria Naraghi's post-quantum soundness work for leanVM
(https://ethresear.ch/t/26382, §5; https://github.com/aryaethn/leanvm-pq-soundness,
Lemma O4 / Definition 7.3').

Compared with `VCVio.Quantum.VC.MultiExtractable`:

* `SharedVCOracle X Y` exposes a single ordinary coherent oracle port on `X × Y` and
  classical reads on `X` over one shared private register `S`, rather than `k` separate ports
  `(O_i)_{i ∈ [k]}`.
* `SharedTpIC k Cm` drops oracle indices (`idx : Fin j.len → Fin k`) from commitment tuples.
* `SharedMultiExtractor.Admissible` drops the distinct-index rejection clause
  (`eq_bot_of_not_injective`), retaining only prefix consistency (`prefix_eq`). Unlike the
  separate-oracle literal definition (`Quantum.MultiExtractor.AdmissibleLiteral`), prefix
  consistency alone admits non-trivial extractors.
* `SharedExtractClaim`, `SharedOpeningClaim`, and `SharedIsMultiExtractableWith` remove all
  `Function.Injective idx` guards and route every commitment check to the single oracle.

## References

* Chiesa, Di, Hu and Zheng, *How to Prove Post-Quantum Security for Succinct Non-Interactive
  Reductions*, ePrint 2025/2166, §7 (pp. 49–51) and §8.3 (pp. 54–56).
* Aria Naraghi, *Post-quantum soundness of leanVM* (https://ethresear.ch/t/26382;
  https://github.com/aryaethn/leanvm-pq-soundness), Definition 7.3' and Lemma O4.
-/

public section

open Matrix MeasureTheory OracleSpec Convexity
open scoped ENNReal Kronecker ComplexOrder

universe u v w u₁ v₁

namespace Quantum

/-! ## Un-indexed commitment tuples and shared multi-extractors -/

/-- Un-indexed commitment tuples `(cm_i)_{i ∈ [j]}` of length `j ∈ [1, k]` (Definition 7.3' of
`leanvm-pq-soundness`, omitting oracle indices). -/
@[expose]
def SharedTpIC (k : ℕ) (Cm : Type u) : Type u :=
  Σ j : TupleLen k, Fin j.len → Cm

/-- Pairs of an un-indexed commitment tuple and a decommitment tuple of matching length. -/
@[expose]
def SharedTpICD (k : ℕ) (Cm : Type u) (Dm : Fin k → Type v) : Type (max u v) :=
  Σ tic : SharedTpIC k Cm, TpDLen k Dm tic.1

section TupleInstances

variable {k : ℕ} {Cm : Type u} {Dm : Fin k → Type v}

instance [Fintype Cm] : Fintype (SharedTpIC k Cm) :=
  inferInstanceAs (Fintype (Σ j : TupleLen k, Fin j.len → Cm))

instance [DecidableEq Cm] : DecidableEq (SharedTpIC k Cm) :=
  inferInstanceAs (DecidableEq (Σ j : TupleLen k, Fin j.len → Cm))

instance [Fintype Cm] [∀ i, Fintype (Dm i)] : Fintype (SharedTpICD k Cm Dm) :=
  inferInstanceAs (Fintype (Σ tic : SharedTpIC k Cm, TpDLen k Dm tic.1))

instance [DecidableEq Cm] [∀ i, DecidableEq (Dm i)] : DecidableEq (SharedTpICD k Cm Dm) :=
  inferInstanceAs (DecidableEq (Σ tic : SharedTpIC k Cm, TpDLen k Dm tic.1))

end TupleInstances

namespace SharedTpIC

variable {k : ℕ} {Cm : Type u}

/-- The prefix `(cm_i)_{i ∈ [j']}` of an un-indexed commitment tuple, for `j' ≤ j`. -/
@[expose]
def «prefix» (tic : SharedTpIC k Cm) (j' : TupleLen k) (h : j'.len ≤ tic.1.len) :
    SharedTpIC k Cm :=
  ⟨j', fun i ↦ tic.2 (Fin.castLE h i)⟩

@[simp]
theorem prefix_fst (tic : SharedTpIC k Cm) (j' : TupleLen k) (h : j'.len ≤ tic.1.len) :
    (tic.prefix j' h).1 = j' :=
  rfl

@[simp]
theorem prefix_apply (tic : SharedTpIC k Cm) (j' : TupleLen k) (h : j'.len ≤ tic.1.len)
    (i : Fin j'.len) :
    (tic.prefix j' h).2 i = tic.2 (Fin.castLE h i) :=
  rfl

/-- The full-length un-indexed commitment tuple `(cm_i)_{i ∈ [k]}`. -/
@[expose]
def full (hk : 1 ≤ k) (cm : Fin k → Cm) : SharedTpIC k Cm :=
  ⟨TupleLen.full hk, cm⟩

@[simp]
theorem full_apply (hk : 1 ≤ k) (cm : Fin k → Cm) (i : Fin k) :
    (full hk cm).2 i = cm i :=
  rfl

end SharedTpIC

/-- A shared-oracle multi-extractor: maps an un-indexed commitment tuple and a basis state of the
shared private register `S` to a decommitment tuple of the same length. -/
structure SharedMultiExtractor (k : ℕ) (Cm : Type u) (Dm : Fin k → Type v) (S : Type w) where
  /-- `MultiExtract'(tic, S)`. -/
  extract : (tic : SharedTpIC k Cm) → S → TpDLen k Dm tic.1

namespace SharedMultiExtractor

variable {k : ℕ} {Cm : Type u} {Dm : Fin k → Type v} {S : Type w}

/-- Admissibility for a shared-oracle multi-extractor (Definition 7.3'): prefix consistency holds
for every un-indexed tuple, without a repeated-index `⊥` clause. -/
structure Admissible (ME : SharedMultiExtractor k Cm Dm S) : Prop where
  /-- The extraction of a prefix equals the prefix of the extraction. -/
  prefix_eq : ∀ (tic : SharedTpIC k Cm) (s : S) (j' : TupleLen k) (h : j'.len ≤ tic.1.len)
    (i : Fin j'.len), ME.extract (tic.prefix j' h) s i = ME.extract tic s (Fin.castLE h i)

end SharedMultiExtractor

/-! ## Purified shared extractor and recording unitaries -/

section SharedUnitaries

variable {k : ℕ} {Cm : Type u} {Dm : Fin k → Type v} {S : Type*} {Z : Type w}
  [AddGroup Z] (ME : SharedMultiExtractor k Cm Dm S) (code : TpDCode k Dm Z)

/-- The basis permutation of the purified shared multi-extractor on `(SharedTpIC × Z) × S`:
`|tic, z⟩|s⟩ ↦ |tic, z + enc(ME.extract tic s)⟩|s⟩`. -/
@[expose]
def sharedExtractPerm : Equiv.Perm ((SharedTpIC k Cm × Z) × S) where
  toFun a := ((a.1.1, a.1.2 + code.enc ⟨a.1.1.1, ME.extract a.1.1 a.2⟩), a.2)
  invFun a := ((a.1.1, a.1.2 - code.enc ⟨a.1.1.1, ME.extract a.1.1 a.2⟩), a.2)
  left_inv a := by simp
  right_inv a := by simp

@[simp]
theorem sharedExtractPerm_apply (tic : SharedTpIC k Cm) (z : Z) (s : S) :
    sharedExtractPerm ME code ((tic, z), s) =
      ((tic, z + code.enc ⟨tic.1, ME.extract tic s⟩), s) :=
  rfl

variable [DecidableEq Cm] [DecidableEq S] [DecidableEq Z]

/-- The purified shared multi-extractor unitary `U_MultiExtract'`. -/
@[expose]
noncomputable def sharedExtractUnitary :
    Matrix ((SharedTpIC k Cm × Z) × S) ((SharedTpIC k Cm × Z) × S) ℂ :=
  basisMatrix (sharedExtractPerm ME code)

theorem sharedExtractUnitary_apply (tic tic' : SharedTpIC k Cm) (z z' : Z) (s s' : S) :
    sharedExtractUnitary ME code ((tic, z), s) ((tic', z'), s') =
      if tic = tic' ∧ z = z' + code.enc ⟨tic'.1, ME.extract tic' s'⟩ ∧ s = s'
        then 1 else 0 := by
  simp only [sharedExtractUnitary, basisMatrix_apply, sharedExtractPerm_apply, Prod.mk.injEq,
    and_assoc]

/-- `sharedExtractUnitary` is unitary. -/
theorem sharedExtractUnitary_mem_unitaryGroup [Fintype Cm] [Fintype S] [Fintype Z] :
    sharedExtractUnitary ME code ∈ unitaryGroup ((SharedTpIC k Cm × Z) × S) ℂ :=
  basisMatrix_perm_mem_unitaryGroup _

/-- The shared recording register: one cell per un-indexed commitment tuple and one cell per
pair `(tic, tdm)`. -/
@[expose]
def SharedRecReg (k : ℕ) (Cm : Type u) (Dm : Fin k → Type v) (Cell : Type w) :
    Type (max u v w) :=
  (SharedTpIC k Cm → Cell) × (SharedTpICD k Cm Dm → Cell)

variable [Fintype Cm] [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]

instance {Cell : Type*} [Fintype Cell] : Fintype (SharedRecReg k Cm Dm Cell) :=
  inferInstanceAs (Fintype ((SharedTpIC k Cm → Cell) × (SharedTpICD k Cm Dm → Cell)))

instance {Cell : Type*} [DecidableEq Cell] : DecidableEq (SharedRecReg k Cm Dm Cell) :=
  inferInstanceAs (DecidableEq ((SharedTpIC k Cm → Cell) × (SharedTpICD k Cm Dm → Cell)))

/-- Equivalence between `SharedRecReg` and its underlying product of cell maps. -/
@[expose]
def SharedRecReg.equiv {Cell : Type*} :
    SharedRecReg k Cm Dm Cell ≃ (SharedTpIC k Cm → Cell) × (SharedTpICD k Cm Dm → Cell) :=
  Equiv.refl _

/-- The shared recording register initialized with every cell at `c`. -/
@[expose]
def SharedRecReg.const {Cell : Type*} (c : Cell) : SharedRecReg k Cm Dm Cell :=
  (fun _ ↦ c, fun _ ↦ c)

variable {Yr Cell : Type*} [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  [Fintype S]

/-- `Record(U)` in the shared-oracle recording experiment: controlled on `tic`, apply `U` to `Yr`
and cell `R_tic`. -/
@[expose]
noncomputable def sharedRecordUnitary (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) :
    Matrix ((SharedTpIC k Cm × Yr) × (S × SharedRecReg k Cm Dm Cell))
      ((SharedTpIC k Cm × Yr) × (S × SharedRecReg k Cm Dm Cell)) ℂ :=
  cellControlled SharedRecReg.equiv Prod.fst U

theorem sharedRecordUnitary_mem_unitaryGroup {U : Matrix (Yr × Cell) (Yr × Cell) ℂ}
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    sharedRecordUnitary (S := S) (k := k) (Cm := Cm) (Dm := Dm) U ∈ unitaryGroup _ ℂ :=
  cellControlled_mem_unitaryGroup _ _ hU

/-- `Record(MultiExtract', U)` in the shared-oracle recording experiment: controlled on `tic` and
`s`, apply `U` to `Yr` and cell `R_(tic, MultiExtract'(tic, s))`. -/
@[expose]
noncomputable def sharedRecordMEUnitary (ME : SharedMultiExtractor k Cm Dm S)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) :
    Matrix ((SharedTpIC k Cm × Yr) × (S × SharedRecReg k Cm Dm Cell))
      ((SharedTpIC k Cm × Yr) × (S × SharedRecReg k Cm Dm Cell)) ℂ :=
  cellControlled (SharedRecReg.equiv.trans (Equiv.prodComm _ _))
    (fun p ↦ (⟨p.1, ME.extract p.1 p.2⟩ : SharedTpICD k Cm Dm)) U

theorem sharedRecordMEUnitary_mem_unitaryGroup (ME : SharedMultiExtractor k Cm Dm S)
    {U : Matrix (Yr × Cell) (Yr × Cell) ℂ} (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    sharedRecordMEUnitary ME U ∈ unitaryGroup _ ℂ :=
  cellControlled_mem_unitaryGroup _ _ hU

end SharedUnitaries

/-! ## Shared emulated vector-commitment oracle -/

section SharedVCOracleDef

variable (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The single ordinary query register `X × Y` of a shared oracle. -/
abbrev sharedOIn : Unit → QReg :=
  fun _ ↦ QReg.of (X × Y)

/-- A shared emulated oracle `EO = (Init, O)` with one ordinary port on `X × Y` and classical
projective reads indexed directly by `X`. -/
structure SharedVCOracle extends EmulatedOracle Unit (sharedOIn X Y) where
  /-- Projective classical read on the shared private register `S`. -/
  classicalRead : ProjectiveClassicalAnswers toEmulatedOracle X (Option Y)

/-- Port registers of `EO^(Ext)` for a shared oracle: the single ordinary port on `X × Y` plus
the extraction port on `SharedTpIC k Cm × Z`. -/
abbrev sharedExtIn (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] : Unit ⊕ Unit → QReg :=
  Sum.elim (sharedOIn X Y) fun _ ↦ QReg.of (SharedTpIC k Cm × Z)

/-- Port registers of `EO^(Record)` for a shared oracle. -/
abbrev sharedRecIn (k : ℕ) (Cm Z Yr : Type) [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] [Fintype Yr] [DecidableEq Yr] : (Unit ⊕ Unit) ⊕ Unit → QReg :=
  Sum.elim (sharedExtIn X Y k Cm Z) fun _ ↦ QReg.of (SharedTpIC k Cm × Yr)

/-- Mixed coherent ordinary calls and classical reads for a shared oracle. -/
abbrev sharedMixedOracleSpec :=
  withReadSpec (EmulatedOracle.cohSpec (sharedOIn X Y)) X (Option Y)

/-- Mixed ordinary/extraction calls and classical reads for a shared oracle. -/
abbrev sharedMixedExtSpec (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] :=
  withReadSpec (EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) X (Option Y)

/-- Mixed ordinary/extraction/record calls and classical reads for a shared oracle. -/
abbrev sharedMixedRecSpec (k : ℕ) (Cm Z Yr : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] [Fintype Yr] [DecidableEq Yr] :=
  withReadSpec (EmulatedOracle.cohSpec (sharedRecIn X Y k Cm Z Yr)) X (Option Y)

end SharedVCOracleDef

namespace SharedVCOracle

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {Dm : Fin k → Type} (E : SharedVCOracle X Y)

/-- Base shared oracle runtime with projective classical reads. -/
@[expose, reducible]
noncomputable def mixedRuntime : QuantumRuntime (sharedMixedOracleSpec X Y) :=
  E.toEmulatedOracle.withClassicalReads E.classicalRead

/-- Extend a shared oracle with the purified shared multi-extractor port. -/
@[expose]
noncomputable def withExtract (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) : EmulatedOracle (Unit ⊕ Unit) (sharedExtIn X Y k Cm Z) :=
  E.toEmulatedOracle.extend (fun _ ↦ sharedExtractUnitary ME code)
    fun _ ↦ sharedExtractUnitary_mem_unitaryGroup ME code

/-- Mixed runtime with coherent ordinary/extraction ports and classical reads. -/
@[expose, reducible]
noncomputable def mixedExtractRuntime (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) : QuantumRuntime (sharedMixedExtSpec X Y k Cm Z) :=
  (E.withExtract ME code).coherent.toRuntime.extend E.classicalRead.step

variable {Yr Cell : Type} [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]

/-- Adjoin the shared recording register `SharedRecReg` initialized to `bot`. -/
@[expose, reducible]
noncomputable def withRecReg (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
    (bot : Cell) : EmulatedOracle (Unit ⊕ Unit) (sharedExtIn X Y k Cm Z) :=
  (E.withExtract ME code).addRegister (QReg.of (SharedRecReg k Cm Dm Cell))
    (SubState.basis (SharedRecReg.const bot))

/-- Shared `EO^(Record)` in the world `Record(U)`. -/
@[expose]
noncomputable def withRecord (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
    (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    EmulatedOracle ((Unit ⊕ Unit) ⊕ Unit) (sharedRecIn X Y k Cm Z Yr) :=
  (E.withRecReg ME code bot).extend (fun _ ↦ sharedRecordUnitary U)
    fun _ ↦ sharedRecordUnitary_mem_unitaryGroup hU

/-- Shared `EO^(Record)` in the world `Record(MultiExtract', U)`. -/
@[expose]
noncomputable def withRecordME (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)
    (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    EmulatedOracle ((Unit ⊕ Unit) ⊕ Unit) (sharedRecIn X Y k Cm Z Yr) :=
  (E.withRecReg ME code bot).extend (fun _ ↦ sharedRecordMEUnitary ME U)
    fun _ ↦ sharedRecordMEUnitary_mem_unitaryGroup ME hU

/-- Frame a classical read past the shared recording register. -/
@[expose]
noncomputable def recordingRead (_ME : SharedMultiExtractor k Cm Dm E.S) (_code : TpDCode k Dm Z)
    (x : X) :
    SubInstrument (Unit × (E.S × SharedRecReg k Cm Dm Cell))
      (Unit × (E.S × SharedRecReg k Cm Dm Cell)) (Option Y) :=
  (E.classicalRead.step x).frame (SharedRecReg k Cm Dm Cell) |>.reindex
    (Equiv.prodAssoc Unit E.S (SharedRecReg k Cm Dm Cell))
    (Equiv.prodAssoc Unit E.S (SharedRecReg k Cm Dm Cell))

/-- Shared recording runtime in the world `Record(U)`. -/
@[expose, reducible]
noncomputable def mixedRecordRuntime (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    QuantumRuntime (sharedMixedRecSpec X Y k Cm Z Yr) :=
  (E.withRecord ME code bot U hU).coherent.toRuntime.extend (E.recordingRead ME code)

/-- Shared recording runtime in the world `Record(MultiExtract', U)`. -/
@[expose, reducible]
noncomputable def mixedRecordMERuntime (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    QuantumRuntime (sharedMixedRecSpec X Y k Cm Z Yr) :=
  (E.withRecordME ME code bot U hU).coherent.toRuntime.extend (E.recordingRead ME code)

/-- Ordinary shared-oracle mass plus full read-input trace in the unsplit world `Record(U)`. -/
@[expose]
noncomputable def recordVCWeight (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    ∀ p, Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).In p ×
      (E.withRecord ME code bot U hU).S)
      ((sharedMixedRecSpec X Y k Cm Z Yr).In p ×
      (E.withRecord ME code bot U hU).S) ℂ → ℝ≥0∞ :=
  QuantumRuntime.withReadWeight fun _ σ ↦ ENNReal.ofReal (MatrixMap.conj
    ((E.withRecord ME code bot U hU).indexProj (.inl (.inl ()))) σ).trace.re

/-- Extraction or recording index mass; read ports contribute zero. -/
@[expose]
noncomputable def recordIndexWeight (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z) (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) (i : (Unit ⊕ Unit) ⊕ Unit) :
    ∀ p, Matrix ((sharedMixedRecSpec X Y k Cm Z Yr).In p ×
      (E.withRecord ME code bot U hU).S)
      ((sharedMixedRecSpec X Y k Cm Z Yr).In p ×
      (E.withRecord ME code bot U hU).S) ℂ → ℝ≥0∞
  | .inl _, σ => ENNReal.ofReal
      (MatrixMap.conj ((E.withRecord ME code bot U hU).indexProj i) σ).trace.re
  | .inr _, _ => 0

end SharedVCOracle

/-! ## Concrete shared random and compressed oracles -/

section ConcreteSharedOracles

variable (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Projective classical read projector on one shared database `Database X Y`. -/
@[expose]
noncomputable def sharedReadProjector (x : X) (a : Option Y) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  compressAll X Y * diagonal (fun D ↦ if D x = a then 1 else 0) * compressAll X Y

theorem sharedReadProjector_hermitian (x : X) (a : Option Y) :
    (sharedReadProjector X Y x a)ᴴ = sharedReadProjector X Y x a := by
  have h : (diagonal (fun D : Database X Y ↦ if D x = a then (1 : ℂ) else 0))ᴴ =
      diagonal (fun D ↦ if D x = a then (1 : ℂ) else 0) := by
    ext D D'
    by_cases he : D = D' <;> by_cases ha : D x = a <;> simp_all [conjTranspose_apply, eq_comm]
  simp only [sharedReadProjector, conjTranspose_mul, conjTranspose_compressAll, h, Matrix.mul_assoc]

section NonemptyY

variable [Nonempty Y]

theorem sharedReadProjector_orthogonal (x : X) (a b : Option Y) :
    sharedReadProjector X Y x a * sharedReadProjector X Y x b =
      if a = b then sharedReadProjector X Y x a else 0 := by
  have h : (diagonal (fun D : Database X Y ↦ if D x = a then (1 : ℂ) else 0)) *
      diagonal (fun D ↦ if D x = b then (1 : ℂ) else 0) =
      if a = b then diagonal (fun D ↦ if D x = a then (1 : ℂ) else 0) else 0 := by
    rw [diagonal_mul_diagonal]
    ext D D'
    by_cases hab : a = b <;> by_cases he : D = D' <;>
      by_cases ha : D x = a <;> by_cases hb : D x = b <;> simp_all
  simp only [sharedReadProjector,
    conj_mul_conj_of_involution _ (compressAll_mul_self X Y), h]
  split_ifs <;> simp

theorem sharedReadProjector_complete (x : X) :
    ∑ a : Option Y, sharedReadProjector X Y x a = 1 := by
  simp only [sharedReadProjector, ← Finset.sum_mul, ← Finset.mul_sum]
  have h : (∑ a : Option Y, diagonal (fun D : Database X Y ↦
      if D x = a then (1 : ℂ) else 0)) = 1 := by
    ext D D'
    by_cases he : D = D'
    · subst D'; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, he]
  rw [h, Matrix.mul_one, compressAll_mul_self]

theorem sharedReadProjector_commute (x y : X) (a b : Option Y) :
    sharedReadProjector X Y x a * sharedReadProjector X Y y b =
      sharedReadProjector X Y y b * sharedReadProjector X Y x a := by
  simp only [sharedReadProjector,
    conj_mul_conj_of_involution _ (compressAll_mul_self X Y), diagonal_mul_diagonal, mul_comm]

end NonemptyY

variable [AddCommGroup Y]

/-- The real random-oracle function `H : X → Y` as a shared emulated oracle with trivial private
register `Unit`. -/
@[expose]
noncomputable def sharedRomVCOracle (H : X → Y) : SharedVCOracle X Y where
  S := QReg.of Unit
  init := SubState.basis ()
  U _ := oracleUnitary H ⊗ₖ (1 : Matrix Unit Unit ℂ)
  unitary _ := kronecker_mem_unitary (oracleUnitary_mem_unitaryGroup H) (one_mem _)
  classicalRead := {
    A := fun x a ↦ if a = some (H x) then 1 else 0
    hermitian := by intros; split_ifs <;> simp
    orthogonal := by
      intro x a b
      by_cases ha : a = some (H x) <;> by_cases hb : b = some (H x) <;> simp_all [eq_comm]
    complete := by intro x; simp
    commute_cells := by intros; split_ifs <;> simp
    commute_ordinary := by intros; split_ifs <;> simp }

theorem sharedReadProjector_commute_ordinary (x : X) (a : Option Y) :
    compressedOracle X Y * (1 ⊗ₖ sharedReadProjector X Y x a) =
      (1 ⊗ₖ sharedReadProjector X Y x a) * compressedOracle X Y := by
  let P : Matrix (Database X Y) (Database X Y) ℂ := diagonal fun D ↦ if D x = a then 1 else 0
  have hP := tableOracle_mul_one_kronecker_comm (X := X) (Y := Y) Database.lookup
    (K := P) (fun D D' h ↦ by
      have he : D = D' := by
        by_contra hn
        exact h (by simp [P, hn])
      rw [he])
  have hC : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ compressAll X Y) *
      (1 ⊗ₖ compressAll X Y) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  change ((1 ⊗ₖ compressAll X Y) * tableOracle Database.lookup * (1 ⊗ₖ compressAll X Y)) *
      (1 ⊗ₖ (compressAll X Y * P * compressAll X Y)) =
    (1 ⊗ₖ (compressAll X Y * P * compressAll X Y)) *
      ((1 ⊗ₖ compressAll X Y) * tableOracle Database.lookup * (1 ⊗ₖ compressAll X Y))
  simp only [← Hybrid.one_kronecker_mul_one_kronecker]
  rw [conj_mul_conj_of_involution _ hC, conj_mul_conj_of_involution _ hC, hP]

/-- **One shared compressed oracle** (Definition 7.3' of `leanvm-pq-soundness`): holds a single
private database `Database X Y` initialized empty, answers queries with
`Quantum.compressedOracle X Y`, and supports classical reads via `sharedReadProjector`. -/
@[expose]
noncomputable def sharedCompressedVCOracle : SharedVCOracle X Y where
  S := QReg.of (Database X Y)
  init := SubState.basis Database.empty
  U _ := compressedOracle X Y
  unitary _ := compressedOracle_mem_unitaryGroup
  classicalRead := {
    A := sharedReadProjector X Y
    hermitian := sharedReadProjector_hermitian X Y
    orthogonal := sharedReadProjector_orthogonal X Y
    complete := sharedReadProjector_complete X Y
    commute_cells := fun c a d b ↦ sharedReadProjector_commute X Y c d a b
    commute_ordinary := fun _ x a ↦ sharedReadProjector_commute_ordinary X Y x a }

end ConcreteSharedOracles

/-! ## Classical calls and challengers over a shared oracle -/

section SharedCalls

variable {k : ℕ} {X Y Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {Dm : Fin k → Type}

/-- Read a classical address `t : X` from a shared oracle's read port. -/
@[expose]
noncomputable def sharedCheckedRead (B : QReg) (t : X) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B (Option Y) :=
  QuantumComp₂.bind (QComp.act (B := QReg.of (Unit × B))
    (SubInstrument.relabel (Equiv.uniqueProd B Unit).symm)) fun _ ↦
    QuantumComp₂.bind (QuantumComp₂.query (spec := sharedMixedExtSpec X Y k Cm Z)
      (.inr t) B (Equiv.refl (Unit × B))) fun a ↦
      QuantumComp₂.bind (QComp.act (SubInstrument.relabel (Equiv.uniqueProd B Unit))) fun _ ↦
        QuantumComp₂.pure a

/-- Uniform coins plus shared checked oracle reads. -/
@[expose]
noncomputable def sharedCheckedOracleImpl (B : QReg) :
    QueryImpl (unifSpec + (X →ₒ Y)) (OptionT (QComp (sharedMixedExtSpec X Y k Cm Z) B B)) :=
  (⟨fun n ↦ OptionT.mk (some <$> QComp.coinImpl (sharedMixedExtSpec X Y k Cm Z) B n)⟩ :
    QueryImpl unifSpec (OptionT (QComp (sharedMixedExtSpec X Y k Cm Z) B B))) +
    (⟨fun t ↦ OptionT.mk (sharedCheckedRead B t)⟩ :
      QueryImpl (X →ₒ Y) (OptionT (QComp (sharedMixedExtSpec X Y k Cm Z) B B)))

/-- Run a classical algorithm with uniform coins and checked reads against a shared oracle. -/
@[expose]
noncomputable def sharedRunClassicalChecked {α : Type} (B : QReg)
    (p : OracleComp (unifSpec + (X →ₒ Y)) α) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B (Option α) :=
  (simulateQ (sharedCheckedOracleImpl B) p).run

/-- Decoded output of a shared extraction port reading. -/
@[expose]
noncomputable def sharedReadExtract (code : TpDCode k Dm Z) (tic : SharedTpIC k Cm) :
    (Σ i : Unit ⊕ Unit, sharedExtIn X Y k Cm Z i) → Option (TpDLen k Dm tic.1)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr _, m⟩ => code.decodeAt tic.1 (m : SharedTpIC k Cm × Z).2

/-- Shared-oracle extraction query on `|tic, 0⟩`. -/
@[expose]
noncomputable def sharedExtractQuery [AddGroup Z] (code : TpDCode k Dm Z) (B : QReg)
    (tic : SharedTpIC k Cm) :
    QComp (EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) B B (Option (TpDLen k Dm tic.1)) :=
  QComp.callBasis (spec := EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) () B
    (⟨.inr (), ((tic, 0) : SharedTpIC k Cm × Z)⟩ :
      Σ i : Unit ⊕ Unit, sharedExtIn X Y k Cm Z i)
    fun o _ ↦ sharedReadExtract code tic o

end SharedCalls

section SharedChallengers

variable {k : ℕ} {X Y Msg Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z]
  {ℓ : Fin k → ℕ} {Td Pf : Fin k → Type}
  (VC : ∀ i, VectorCommitment X Y Msg Cm (Td i) (Pf i) (ℓ i))

/-- Run `VC_i.Check^{O}` against the shared oracle from inside an experiment. -/
@[expose]
noncomputable def sharedCheckAt (B : QReg) (i : Fin k) (cm : Cm)
    (ans : PartialVec (ℓ i) Msg) (pf : Pf i) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool := do
  let result ← sharedRunClassicalChecked B ((VC i).check cm ans pf)
  pure (result.getD false)

/-- Un-indexed P3 claim: commitments and the subset `W` of checked positions. -/
structure SharedExtractClaim (k : ℕ) (Cm : Type) where
  /-- The un-indexed commitments `(cm_i)_{i ∈ [k]}`. -/
  cm : Fin k → Cm
  /-- The subset `W` of positions whose openings are checked. -/
  W : Finset (Fin k)

variable [AddGroup Z]

/-- Shared-oracle P3 challenger: extract without oracle indices, open all positions, check all
positions in `W` against the single shared oracle, and report `!b ∧ |W| ≤ n`. -/
@[expose]
noncomputable def sharedExtractChallenger (code : TpDCode k (DmOf ℓ Msg Td) Z) (hk : 1 ≤ k)
    (n : ℕ) (c : SharedExtractClaim k Cm) (B : QReg) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  QuantumComp₂.bind (QuantumComp.liftOrdinary
    (sharedExtractQuery code B (SharedTpIC.full hk c.cm))) fun
    | none => QuantumComp₂.pure false
    | some tdm =>
      (QComp.pi fun i : Fin k ↦
        openAt VC B i (tdm i).1.dom (tdm i).2).bind fun pf ↦
        (QComp.allIn c.W fun i ↦
          sharedCheckAt VC B i (c.cm i) (tdm i).1 (pf i)).bind fun b ↦
          QuantumComp₂.pure (!b && decide (c.W.card ≤ n))

/-- Un-indexed P4 claim: commitments, answers, proofs, and the first-batch position set `W`. -/
structure SharedOpeningClaim (k : ℕ) (Cm Msg : Type) (ℓ : Fin k → ℕ) (Pf : Fin k → Type) where
  /-- The un-indexed commitments `(cm_i)_{i ∈ [k]}`. -/
  cm : Fin k → Cm
  /-- The supplied answers `ans_i`. -/
  ans : ∀ i, PartialVec (ℓ i) Msg
  /-- The supplied opening proofs `pf_i`. -/
  pf : ∀ i, Pf i
  /-- The first-batch positions checked before extraction. -/
  W : Finset (Fin k)

/-- Finishing step of the shared-oracle P4 challenger (no distinct-index condition). -/
@[expose]
noncomputable def sharedOfflineFinish [DecidableEq Msg] [∀ i, DecidableEq (Pf i)]
    (hk : 1 ≤ k) (qs : ℕ) (c : SharedOpeningClaim k Cm Msg ℓ Pf) (B : QReg)
    (r : Bool × Option (TpDLen k (DmOf ℓ Msg Td) (TupleLen.full hk)) × Bool) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  match r.2.1 with
  | none => QuantumComp₂.pure false
  | some tdm => (QComp.pi fun i : Fin k ↦
      openAt VC B i (c.ans i).dom (tdm i).2).bind fun pf' ↦
        QuantumComp₂.pure (r.1 && r.2.2 &&
          decide (∃ i : Fin k, ¬ PartialVec.Agrees (tdm i).1 (c.ans i) ∨ pf' i ≠ c.pf i) &&
          decide (∑ i, (c.ans i).dom.card ≤ qs))

/-- Shared-oracle P4 challenger: check `W`, extract, check `Wᶜ`, re-open from extracted trapdoors,
and report `b₁ ∧ b₂ ∧ (∃ i, mismatch_i) ∧ (∑ |Q_i| ≤ qs)`. -/
@[expose]
noncomputable def sharedOfflineChallenger [DecidableEq Msg] [∀ i, DecidableEq (Pf i)]
    (code : TpDCode k (DmOf ℓ Msg Td) Z) (hk : 1 ≤ k) (qs : ℕ)
    (c : SharedOpeningClaim k Cm Msg ℓ Pf) (B : QReg) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  (QComp.allIn c.W fun i ↦ sharedCheckAt VC B i (c.cm i) (c.ans i) (c.pf i)).bind fun b₁ ↦
    QuantumComp₂.bind (QuantumComp.liftOrdinary
      (sharedExtractQuery code B (SharedTpIC.full hk c.cm))) fun otdm ↦
      (QComp.allIn c.Wᶜ fun i ↦
        sharedCheckAt VC B i (c.cm i) (c.ans i) (c.pf i)).bind fun b₂ ↦
        sharedOfflineFinish VC (Z := Z) hk qs c B (b₁, otdm, b₂)

end SharedChallengers

/-! ## Shared-oracle multi-extractability properties (P1–P5) -/

section SharedProperties

variable {k : ℕ} {X Y Msg Cm Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z]

/-- **Shared P1**: simulation indistinguishability against a mixture over shared-oracle mixed
runtimes. -/
@[expose]
def SharedSimulates {Ω : Type*} (p : StdSimplex ℝ Ω)
    (Ref : Ω → QuantumRuntime (sharedMixedOracleSpec X Y))
    (E : SharedVCOracle X Y) (κsim : ℕ → ℝ≥0∞) : Prop :=
  ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (sharedMixedOracleSpec X Y) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A), x.IsTotalQueryBound t →
    E.mixedRuntime.evalDistMap .instruments x ρ f {true} ≤
        mixedLawWith p Ref .instruments x ρ (fun _ ↦ f) {true} + κsim t ∧
      mixedLawWith p Ref .instruments x ρ (fun _ ↦ f) {true} ≤
        E.mixedRuntime.evalDistMap .instruments x ρ f {true} + κsim t

/-- **Shared P2 (first half)**: self-commutativity of the single shared oracle on two query
registers sharing its private register `E.S`. -/
@[expose]
def SharedOraclesCommute (E : SharedVCOracle X Y) : Prop :=
  onFactor (slotSnd (X × Y) (X × Y) E.S) (E.U ()) *
      onFactor (slotFst (X × Y) (X × Y) E.S) (E.U ()) =
    onFactor (slotFst (X × Y) (X × Y) E.S) (E.U ()) *
      onFactor (slotSnd (X × Y) (X × Y) E.S) (E.U ())

/-- The shared compressed oracle commutes with itself on two query registers. -/
theorem sharedCompressedVCOracle_commute [AddCommGroup Y] :
    SharedOraclesCommute (sharedCompressedVCOracle X Y) := by
  unfold SharedOraclesCommute sharedCompressedVCOracle
  let C : Matrix (Database X Y) (Database X Y) ℂ := compressAll X Y
  let T : Matrix (X × Y) (X × Y) ℂ → Matrix (Database X Y) (Database X Y) ℂ := fun _ ↦ 1
  have h1 : (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ C =
      (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ C := rfl
  have hC : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ C) *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ C) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  have hf : onFactor (slotFst (X × Y) (X × Y) (Database X Y)) (compressedOracle X Y) =
      ((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ C) *
        onFactor (slotFst (X × Y) (X × Y) (Database X Y)) (tableOracle Database.lookup) *
        ((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ C) := by
    rw [compressedOracle, onFactor_mul, onFactor_mul, onFactor_slotFst_one_kronecker]
    rfl
  have hs : onFactor (slotSnd (X × Y) (X × Y) (Database X Y)) (compressedOracle X Y) =
      ((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ C) *
        onFactor (slotSnd (X × Y) (X × Y) (Database X Y)) (tableOracle Database.lookup) *
        ((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ C) := by
    rw [compressedOracle, onFactor_mul, onFactor_mul, onFactor_slotSnd_one_kronecker]
    rfl
  have hCC : ((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ C) *
      ((1 : Matrix ((X × Y) × (X × Y)) ((X × Y) × (X × Y)) ℂ) ⊗ₖ C) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  rw [hf, hs]
  rw [conj_mul_conj_of_involution _ hCC, conj_mul_conj_of_involution _ hCC,
    tableOracle_slotSnd_mul_slotFst_comm]

/-- Output register of a shared P2 adversary. -/
abbrev SharedComOut (k : ℕ) (X Y Cm Z : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] (Env : QReg) :
    QReg :=
  QReg.of (((X × Y) × (SharedTpIC k Cm × Z)) × Env)

/-- Output register of a shared P2 read comparison. -/
abbrev SharedReadComOut (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] (Env : QReg) : QReg :=
  QReg.of ((SharedTpIC k Cm × Z) × Env)

variable [AddGroup Z] {Dm : Fin k → Type}
  (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S) (code : TpDCode k Dm Z)

/-- Commutation defect `C = U_ME O − O U_ME` for a shared oracle. -/
@[expose]
noncomputable def sharedComDefect (Env : QReg) :
    Matrix (SharedComOut k X Y Cm Z Env × E.S) (SharedComOut k X Y Cm Z Env × E.S) ℂ :=
  onFactor (slotSnd₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S) (sharedExtractUnitary ME code) *
      onFactor (slotFst₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S) (E.U ()) -
    onFactor (slotFst₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S) (E.U ()) *
      onFactor (slotSnd₃ (X × Y) (SharedTpIC k Cm × Z) Env E.S) (sharedExtractUnitary ME code)

/-- Squared ordinary commutation error for a shared oracle. -/
@[expose]
noncomputable def sharedComError {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (sharedMixedExtSpec X Y k Cm Z) A
      (SharedComOut k X Y Cm Z Env) α) (ρ : SubState A) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (sharedComDefect E ME code Env *
    (show Matrix (SharedComOut k X Y Cm Z Env × E.S)
        (SharedComOut k X Y Cm Z Env × E.S) ℂ from
      ((E.mixedExtractRuntime ME code).jointPost₂ .instruments x ρ a).matrix) *
      (sharedComDefect E ME code Env)ᴴ).trace.re

/-- Read/extraction defect for a shared oracle. -/
@[expose]
noncomputable def sharedReadComDefect (Env : QReg) (c : X) (a : Option Y) :
    Matrix (SharedReadComOut k Cm Z Env × E.S) (SharedReadComOut k Cm Z Env × E.S) ℂ :=
  let U := onFactor (slotFst (SharedTpIC k Cm × Z) Env E.S) (sharedExtractUnitary ME code)
  let J := (1 : Matrix (SharedReadComOut k Cm Z Env) (SharedReadComOut k Cm Z Env) ℂ) ⊗ₖ
    E.classicalRead.A c a
  J * U - U * J

/-- Squared read/extraction commutation error for a shared oracle. -/
@[expose]
noncomputable def sharedReadComError {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (sharedMixedExtSpec X Y k Cm Z) A
      (SharedReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → X) : ℝ≥0∞ :=
  ∑' l, ∑ a, ENNReal.ofReal (sharedReadComDefect E ME code Env (c l) a *
    (show Matrix (SharedReadComOut k Cm Z Env × E.S)
        (SharedReadComOut k Cm Z Env × E.S) ℂ from
      ((E.mixedExtractRuntime ME code).jointPost₂ .instruments x ρ l).matrix) *
    (sharedReadComDefect E ME code Env (c l) a)ᴴ).trace.re

/-- **Shared P2 (second half)**: commutation error bound for ordinary queries and checked reads
against `EO^(Ext)`. -/
@[expose]
def SharedComBound (κcom : ℕ → ℝ≥0∞) : Prop :=
  (∀ (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (sharedMixedExtSpec X Y k Cm Z) A
      (SharedComOut k X Y Cm Z Env) α) (ρ : SubState A),
    x.IsTotalQueryBound t → sharedComError E ME code x ρ ≤ κcom t) ∧
  (∀ (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (sharedMixedExtSpec X Y k Cm Z) A
      (SharedReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → X),
    x.IsTotalQueryBound t → sharedReadComError E ME code x ρ c ≤ κcom t)

variable {ℓ : Fin k → ℕ} {Td Pf : Fin k → Type}
  (VC : ∀ i, VectorCommitment X Y Msg Cm (Td i) (Pf i) (ℓ i))

/-- **Shared P3**: multi-extraction correctness over one shared oracle. -/
@[expose]
def SharedExtractionCorrect (E : SharedVCOracle X Y)
    (ME : SharedMultiExtractor k Cm (DmOf ℓ Msg Td) E.S)
    (code : TpDCode k (DmOf ℓ Msg Td) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t n : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) W A)
    (claim : ∀ u, W u → SharedExtractClaim k Cm) (ρ : SubState A),
    n ≤ k → x.IsQueryBound (fun _ ↦ t) →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inl ()) ≤ wVC →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inr ()) ≤ wME →
    (E.mixedExtractRuntime ME code).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        sharedExtractChallenger VC code hk n (claim u y) u) ρ Sigma.snd {true} ≤ κ t wVC wME n

/-- **Shared P4**: offline extractability over one shared oracle. -/
@[expose]
def SharedOfflineExtractable [DecidableEq Msg] [∀ i, DecidableEq (Pf i)]
    (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm (DmOf ℓ Msg Td) E.S)
    (code : TpDCode k (DmOf ℓ Msg Td) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t qs : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) W A)
    (claim : ∀ u, W u → SharedOpeningClaim k Cm Msg ℓ Pf) (ρ : SubState A),
    x.IsQueryBound (fun _ ↦ t) →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inl ()) ≤ wVC →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inr ()) ≤ wME →
    (E.mixedExtractRuntime ME code).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        sharedOfflineChallenger VC code hk qs (claim u y) u) ρ Sigma.snd {true} ≤
      κ t wVC wME qs

/-- **Shared P5**: online indistinguishability over one shared oracle in square-root form. -/
@[expose]
def SharedOnlineIndistinguishable [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
    (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm Dm E.S)
    (code : TpDCode k Dm Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ (Yr Cell : Type) [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell] (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (t : ℕ) (wVC wME wRec : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (sharedMixedRecSpec X Y k Cm Z Yr) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A),
    x.IsTotalQueryBound t →
    (E.mixedRecordRuntime ME code bot U hU).totalWeight .instruments
      (E.recordVCWeight ME code bot U hU) x
      (ρ.matrix ⊗ₖ (E.withRecord ME code bot U hU).init.matrix) ≤ wVC →
    (E.mixedRecordRuntime ME code bot U hU).totalWeight .instruments
      (E.recordIndexWeight ME code bot U hU (.inl (.inr ()))) x
      (ρ.matrix ⊗ₖ (E.withRecord ME code bot U hU).init.matrix) ≤ wME →
    (E.mixedRecordRuntime ME code bot U hU).totalWeight .instruments
      (E.recordIndexWeight ME code bot U hU (.inr ())) x
      (ρ.matrix ⊗ₖ (E.withRecord ME code bot U hU).init.matrix) ≤ wRec →
    (E.mixedRecordRuntime ME code bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) ≤
      (E.mixedRecordMERuntime ME code bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) + κ t wVC wME wRec ^ (2⁻¹ : ℝ) ∧
    (E.mixedRecordMERuntime ME code bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) ≤
      (E.mixedRecordRuntime ME code bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) + κ t wVC wME wRec ^ (2⁻¹ : ℝ)

variable [Fintype Msg] [DecidableEq Msg] [∀ i, Fintype (Td i)] [∀ i, DecidableEq (Td i)]
  [∀ i, DecidableEq (Pf i)]

/-- **Shared-oracle multi-extractability for a given oracle, extractor and encoding**
(Definition 7.3' of `leanvm-pq-soundness`): `ME` is admissible without index rejection, and the
shared-oracle forms of P1–P5 hold with errors `κ`. -/
structure SharedIsMultiExtractableWith
    (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm (DmOf ℓ Msg Td) E.S)
    (code : TpDCode k (DmOf ℓ Msg Td) Z)
    {Ω : Type*} (p : StdSimplex ℝ Ω)
    (Ref : Ω → QuantumRuntime (sharedMixedOracleSpec X Y)) (κ : MEErrors) : Prop where
  /-- Admissibility without `eq_bot_of_not_injective`: prefix consistency for all tuples. -/
  admissible : ME.Admissible
  /-- P1: simulation indistinguishability against `Ref`. -/
  sim : SharedSimulates.{v, w} p Ref E κ.sim
  /-- P2, first half: self-commutativity of the shared oracle. -/
  commute : SharedOraclesCommute E
  /-- P2, second half: commutation error bound for queries and classical reads. -/
  com : SharedComBound.{v, w} E ME code κ.com
  /-- P3: multi-extraction correctness over the shared oracle. -/
  extract : SharedExtractionCorrect.{v, w} VC E ME code κ.extract
  /-- P4: offline extractability over the shared oracle. -/
  offline : SharedOfflineExtractable.{v, w} VC E ME code κ.offline
  /-- P5: online indistinguishability over the shared oracle. -/
  online : SharedOnlineIndistinguishable.{v, w} E ME code κ.online

/-- Monotonicity of `SharedIsMultiExtractableWith` in `MEErrors`. -/
theorem SharedIsMultiExtractableWith.mono
    {VC : ∀ i, VectorCommitment X Y Msg Cm (Td i) (Pf i) (ℓ i)}
    {E : SharedVCOracle X Y} {ME : SharedMultiExtractor k Cm (DmOf ℓ Msg Td) E.S}
    {code : TpDCode k (DmOf ℓ Msg Td) Z} {Ω : Type*} {p : StdSimplex ℝ Ω}
    {Ref : Ω → QuantumRuntime (sharedMixedOracleSpec X Y)} {κ κ' : MEErrors}
    (h : SharedIsMultiExtractableWith.{v, w} VC E ME code p Ref κ) (hκ : κ ≤ κ') :
    SharedIsMultiExtractableWith.{v, w} VC E ME code p Ref κ' where
  admissible := h.admissible
  sim t A W x f ρ hx :=
    ⟨(h.sim t x f ρ hx).1.trans (add_le_add le_rfl (hκ.1 t)),
      (h.sim t x f ρ hx).2.trans (add_le_add le_rfl (hκ.1 t))⟩
  commute := h.commute
  com := ⟨fun t A Env α x ρ hx ↦ (h.com.1 t x ρ hx).trans (hκ.2.1 t),
    fun t A Env α x ρ c hx ↦ (h.com.2 t x ρ c hx).trans (hκ.2.1 t)⟩
  extract hk t n wVC wME A W x claim ρ hn hx h₁ h₂ :=
    (h.extract hk t n wVC wME x claim ρ hn hx h₁ h₂).trans (hκ.2.2.1 t wVC wME n)
  offline hk t qs wVC wME A W x claim ρ hx h₁ h₂ :=
    (h.offline hk t qs wVC wME x claim ρ hx h₁ h₂).trans (hκ.2.2.2.1 t wVC wME qs)
  online Yr Cell _ _ _ _ bot U hU t wVC wME wRec A W x f ρ hx h₁ h₂ h₃ := by
    have hle : κ.online t wVC wME wRec ^ (2⁻¹ : ℝ) ≤ κ'.online t wVC wME wRec ^ (2⁻¹ : ℝ) :=
      ENNReal.rpow_le_rpow (hκ.2.2.2.2 t wVC wME wRec) (by norm_num)
    obtain ⟨h₄, h₅⟩ := h.online Yr Cell bot U hU t wVC wME wRec x f ρ hx h₁ h₂ h₃
    exact ⟨h₄.trans (add_le_add le_rfl hle), h₅.trans (add_le_add le_rfl hle)⟩

end SharedProperties

/-! ## Shape-dependent commitment families over a shared oracle -/

section ShapedVC

variable {k : ℕ} {X Y Msg Cm Shape : Type} [Fintype Shape] [DecidableEq Shape]

/-- A shape-indexed family of `k` vector commitments over the shared oracle `X →ₒ Y`, where
the shape `σ : Shape` (determining message length `len i σ`, trapdoor `Td i σ`, and proof
`Pf i σ`) may vary dynamically per position `i` as a function of data absorbed before root `i`
(such as round-1 plain scalars and the statement IV). -/
structure ShapedVCFamily (k : ℕ) (X Y Msg Cm Shape : Type)
    [Fintype Shape] [DecidableEq Shape] where
  /-- Message length at position `i` under shape `σ`. -/
  len : Fin k → Shape → ℕ
  /-- Trapdoor type at position `i` under shape `σ`. -/
  Td : Fin k → Shape → Type
  /-- Proof type at position `i` under shape `σ`. -/
  Pf : Fin k → Shape → Type
  tdFintype : ∀ i σ, Fintype (Td i σ)
  tdDecidableEq : ∀ i σ, DecidableEq (Td i σ)
  pfDecidableEq : ∀ i σ, DecidableEq (Pf i σ)
  /-- Component vector commitment at position `i` and shape `σ`. -/
  vc : ∀ i σ, VectorCommitment X Y Msg Cm (Td i σ) (Pf i σ) (len i σ)

/-- Sigma-packaged decommitment type at position `i` for a `ShapedVCFamily`, bundling the
extracted shape `σ` together with its partial message vector and trapdoor. Keeping this family
indexed only by `Fin k` allows `TpD`, `TpDCode`, `SharedMultiExtractor`, and P1/P2/P5 to remain
unchanged. -/
@[expose]
def ShapedDm (F : ShapedVCFamily k X Y Msg Cm Shape) (i : Fin k) : Type :=
  Σ σ : Shape, PartialVec (F.len i σ) Msg × F.Td i σ

instance [Fintype Msg] (F : ShapedVCFamily k X Y Msg Cm Shape) (i : Fin k) :
    Fintype (ShapedDm F i) :=
  let _ := F.tdFintype i
  inferInstanceAs (Fintype (Σ σ : Shape, PartialVec (F.len i σ) Msg × F.Td i σ))

instance [DecidableEq Msg] (F : ShapedVCFamily k X Y Msg Cm Shape) (i : Fin k) :
    DecidableEq (ShapedDm F i) :=
  let _ := F.tdDecidableEq i
  inferInstanceAs (DecidableEq (Σ σ : Shape, PartialVec (F.len i σ) Msg × F.Td i σ))

/-- Strict prefix `(cm_r)_{r < i}` of a commitment tuple `tic` strictly before index `i`. -/
@[expose]
def strictPrefix (tic : SharedTpIC k Cm) (i : Fin tic.1.len) : Fin i.1 → Cm :=
  fun r ↦ tic.2 ⟨r.1, lt_trans r.2 i.2⟩

/-- Strict prefix `(cm_r)_{r < i}` of a full commitment tuple `cm : Fin k → Cm`. -/
@[expose]
def strictPrefixFull (cm : Fin k → Cm) (i : Fin k) : Fin i.1 → Cm :=
  fun r ↦ cm ⟨r.1, lt_trans r.2 i.2⟩

/-- Rule selecting the runtime shape `σ : Shape` at position `i` solely from data absorbed before
root `i`: statement/IV metadata `Option Stmt`, strictly earlier commitments `Fin i.1 → Cm`, and
the current position's pre-root plain message `Plain`. -/
structure ShapedRule (k : ℕ) (Cm Plain Stmt Shape : Type) where
  /-- Project the pre-root plain data from commitment `cm`. -/
  plainOf : Cm → Plain
  /-- Determine position `i`'s shape from statement metadata, strict prior prefix, and pre-root
  plain message. -/
  shapeAt : Option Stmt → (i : Fin k) → (Fin i.1 → Cm) → Plain → Shape

namespace ShapedRule

variable {Plain Stmt : Type}

/-- Evaluate the shape at position `i` of a partial tuple `tic` under statement metadata `stmt?`.
Depends only on `tic`'s prefix up to `i`, preserving `SharedMultiExtractor.Admissible.prefix_eq`.
-/
@[expose]
def atTuple (rule : ShapedRule k Cm Plain Stmt Shape) (stmt? : Option Stmt)
    (tic : SharedTpIC k Cm) (i : Fin tic.1.len) : Shape :=
  rule.shapeAt stmt? (Fin.castLE tic.1.len_le i) (strictPrefix tic i)
    (rule.plainOf (tic.2 i))

/-- Evaluate the shape at position `i` of a full tuple `cm` under statement metadata `stmt?`. -/
@[expose]
def atFull (rule : ShapedRule k Cm Plain Stmt Shape) (stmt? : Option Stmt)
    (cm : Fin k → Cm) (i : Fin k) : Shape :=
  rule.shapeAt stmt? i (strictPrefixFull cm i) (rule.plainOf (cm i))

omit [Fintype Shape] [DecidableEq Shape] in
theorem atTuple_prefix (rule : ShapedRule k Cm Plain Stmt Shape) (stmt? : Option Stmt)
    (tic : SharedTpIC k Cm) (j' : TupleLen k) (h : j'.len ≤ tic.1.len) (i : Fin j'.len) :
    rule.atTuple stmt? (tic.prefix j' h) i = rule.atTuple stmt? tic (Fin.castLE h i) :=
  rfl

end ShapedRule

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Cm] [DecidableEq Cm] [Fintype Msg] [DecidableEq Msg]

/-- Run `(F.vc i σ).opening Q td` inside an experiment. -/
@[expose]
noncomputable def shapedOpenAt {spec : QuantumOracleSpec.{u₁, v₁}}
    (F : ShapedVCFamily k X Y Msg Cm Shape) (B : QReg) (i : Fin k) (σ : Shape)
    (Q : Finset (Fin (F.len i σ))) (td : F.Td i σ) : QComp spec B B (F.Pf i σ) :=
  ((F.vc i σ).opening Q td).toQuantumAt (QComp.coinImpl spec B)

/-- Run `(F.vc i σ).check cm ans pf` against the shared oracle's checked reads. -/
@[expose]
noncomputable def shapedCheckAt {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (B : QReg) (i : Fin k) (σ : Shape)
    (cm : Cm) (ans : PartialVec (F.len i σ) Msg) (pf : F.Pf i σ) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool := do
  let result ← sharedRunClassicalChecked B ((F.vc i σ).check cm ans pf)
  pure (result.getD false)

/-- Check that every position `i : Fin k` in `S` passes `(F.vc i (σ i)).check`. -/
@[expose]
noncomputable def shapedCheckAllIn {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (B : QReg) (W : Finset (Fin k))
    (σ : Fin k → Shape) (cm : Fin k → Cm) (ans : ∀ i, PartialVec (F.len i (σ i)) Msg)
    (pf : ∀ i, F.Pf i (σ i)) : QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  QComp.allIn W fun i ↦ shapedCheckAt F B i (σ i) (cm i) (ans i) (pf i)

/-- Shared-oracle P3 challenger over a shape-dependent commitment family: extract
`(σ_i, m_i, td_i)` for every `i`, open at the extracted shape `σ_i`, check every `i ∈ c.W` against
the shared oracle, and report `!b ∧ |W| ≤ n`. -/
@[expose]
noncomputable def shapedExtractChallenger {Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (code : TpDCode k (ShapedDm F) Z)
    (hk : 1 ≤ k) (n : ℕ) (c : SharedExtractClaim k Cm) (B : QReg) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  QuantumComp₂.bind (QuantumComp.liftOrdinary
    (sharedExtractQuery code B (SharedTpIC.full hk c.cm))) fun
    | none => QuantumComp₂.pure false
    | some tdm =>
      (QComp.pi fun i : Fin k ↦
        shapedOpenAt F B i (tdm i).1 (tdm i).2.1.dom (tdm i).2.2).bind fun pf ↦
        (QComp.allIn c.W fun i ↦
          shapedCheckAt F B i (tdm i).1 (c.cm i) (tdm i).2.1 (pf i)).bind fun b ↦
          QuantumComp₂.pure (!b && decide (c.W.card ≤ n))

/-- Shape-dependent P4 claim: claimed statement/IV metadata `stmt?`, commitments `cm`,
shape-indexed answers `ans` and proofs `pf` at the shapes induced by `(stmt?, pre, plain)`, and
first-batch check set `W`. -/
structure ShapedOpeningClaim (k : ℕ) (Cm Msg Plain Stmt Shape : Type)
    [Fintype Shape] [DecidableEq Shape] (F : ShapedVCFamily k X Y Msg Cm Shape)
    (rule : ShapedRule k Cm Plain Stmt Shape) where
  /-- Claimed statement / IV metadata (bound by position `0` checks when checked). -/
  stmt? : Option Stmt
  /-- Un-indexed commitments `(cm_i)_{i ∈ [k]}`. -/
  cm : Fin k → Cm
  /-- Claimed partial openings at the shapes prescribed prior to each root. -/
  ans : ∀ i : Fin k, PartialVec (F.len i (rule.atFull stmt? cm i)) Msg
  /-- Claimed opening proofs at the prescribed shapes. -/
  pf : ∀ i : Fin k, F.Pf i (rule.atFull stmt? cm i)
  /-- First-batch positions checked before extraction. -/
  W : Finset (Fin k)

/-- Compare a single extracted decommitment against a claimed opening when their shapes agree. -/
@[expose]
noncomputable def shapedMismatchEq {spec : QuantumOracleSpec.{u₁, v₁}}
    (F : ShapedVCFamily k X Y Msg Cm Shape) (B : QReg) (i : Fin k)
    {σ₁ σ₂ : Shape} (hσ : σ₁ = σ₂)
    (m : PartialVec (F.len i σ₁) Msg) (td : F.Td i σ₁)
    (ans : PartialVec (F.len i σ₂) Msg) (pf : F.Pf i σ₂) :
    QComp spec B B Bool := by
  subst hσ
  let _ := F.pfDecidableEq i σ₁
  exact (shapedOpenAt F B i σ₁ ans.dom td).bind fun pf' ↦
    QuantumComp₂.pure (decide (¬ PartialVec.Agrees m ans ∨ pf' ≠ pf))

/-- Compare extracted `(tdm i)` against claimed `(ans i, pf i)`: a mismatch occurs whenever the
extracted shape differs from the claimed shape OR re-opening disagrees on `ans`/`pf`. -/
@[expose]
noncomputable def shapedMismatchAt {spec : QuantumOracleSpec.{u₁, v₁}}
    (F : ShapedVCFamily k X Y Msg Cm Shape) (B : QReg) (i : Fin k) (σ₂ : Shape)
    (tdm : ShapedDm F i) (ans : PartialVec (F.len i σ₂) Msg) (pf : F.Pf i σ₂) :
    QComp spec B B Bool :=
  if hσ : tdm.1 = σ₂ then
    shapedMismatchEq F B i hσ tdm.2.1 tdm.2.2 ans pf
  else
    QuantumComp₂.pure true

/-- Any-mismatch fold over `Fin k` for `shapedOfflineFinish`. -/
@[expose]
noncomputable def shapedAnyMismatch {Plain Stmt : Type}
    {F : ShapedVCFamily k X Y Msg Cm Shape} {rule : ShapedRule k Cm Plain Stmt Shape}
    {spec : QuantumOracleSpec.{u₁, v₁}} (B : QReg)
    (c : ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule)
    (tdm : ∀ i : Fin k, ShapedDm F i) : QComp spec B B Bool :=
  (QComp.pi fun i : Fin k ↦
    shapedMismatchAt F B i (rule.atFull c.stmt? c.cm i) (tdm i) (c.ans i) (c.pf i)).bind
    fun bs ↦ QuantumComp₂.pure (decide (∃ i : Fin k, bs i = true))

/-- Finishing step of the shape-dependent shared-oracle P4 challenger, verifying `ivAccept hk c`
and checking shape + message/proof agreement for all positions. -/
@[expose]
noncomputable def shapedOfflineFinish {Plain Stmt Z : Type}
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    {F : ShapedVCFamily k X Y Msg Cm Shape} {rule : ShapedRule k Cm Plain Stmt Shape}
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (hk : 1 ≤ k) (qs : ℕ) (c : ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule)
    (B : QReg)
    (r : Bool × Option (TpDLen k (ShapedDm F) (TupleLen.full hk)) × Bool) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  match r.2.1 with
  | none => QuantumComp₂.pure false
  | some tdm =>
    (shapedAnyMismatch B c tdm).bind fun mm ↦
      QuantumComp₂.pure (r.1 && r.2.2 && ivAccept hk c && mm &&
        decide (∑ i, (c.ans i).dom.card ≤ qs))

/-- Shape-dependent shared-oracle P4 challenger: verify `c.W`, extract, verify `c.Wᶜ`, and run
`shapedOfflineFinish`. -/
@[expose]
noncomputable def shapedOfflineChallenger {Plain Stmt Z : Type}
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (rule : ShapedRule k Cm Plain Stmt Shape)
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (code : TpDCode k (ShapedDm F) Z) (hk : 1 ≤ k) (qs : ℕ)
    (c : ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule) (B : QReg) :
    QComp (sharedMixedExtSpec X Y k Cm Z) B B Bool :=
  (shapedCheckAllIn F B c.W (rule.atFull c.stmt? c.cm) c.cm c.ans c.pf).bind fun b₁ ↦
    QuantumComp₂.bind (QuantumComp.liftOrdinary
      (sharedExtractQuery code B (SharedTpIC.full hk c.cm))) fun otdm ↦
      (shapedCheckAllIn F B c.Wᶜ (rule.atFull c.stmt? c.cm) c.cm c.ans c.pf).bind fun b₂ ↦
        shapedOfflineFinish ivAccept hk qs c B (b₁, otdm, b₂)

/-- **Shape-dependent Shared P3**: multi-extraction correctness over a `ShapedVCFamily`. -/
@[expose]
def ShapedExtractionCorrect {Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (E : SharedVCOracle X Y)
    (ME : SharedMultiExtractor k Cm (ShapedDm F) E.S) (code : TpDCode k (ShapedDm F) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t n : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) W A)
    (claim : ∀ u, W u → SharedExtractClaim k Cm) (ρ : SubState A),
    n ≤ k → x.IsQueryBound (fun _ ↦ t) →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inl ()) ≤ wVC →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inr ()) ≤ wME →
    (E.mixedExtractRuntime ME code).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        shapedExtractChallenger F code hk n (claim u y) u) ρ Sigma.snd {true} ≤ κ t wVC wME n

/-- **Shape-dependent Shared P4**: offline extractability over a `ShapedVCFamily` whose shapes
depend on prior data (`rule`) and whose statement metadata is verified by `ivAccept`. -/
@[expose]
def ShapedOfflineExtractable {Plain Stmt Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (rule : ShapedRule k Cm Plain Stmt Shape)
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm (ShapedDm F) E.S)
    (code : TpDCode k (ShapedDm F) Z) (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t qs : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (sharedExtIn X Y k Cm Z)) W A)
    (claim : ∀ u, W u → ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule)
    (ρ : SubState A),
    x.IsQueryBound (fun _ ↦ t) →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inl ()) ≤ wVC →
    (E.withExtract ME code).totalMass .instruments x (ρ.matrix ⊗ₖ E.init.matrix) (.inr ()) ≤ wME →
    (E.mixedExtractRuntime ME code).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        shapedOfflineChallenger F rule ivAccept code hk qs (claim u y) u) ρ Sigma.snd {true} ≤
      κ t wVC wME qs

/-- **Shape-dependent shared-oracle multi-extractability** (CDHZ Def. 7.3' + step (j) of O4):
bundles `Admissible` (with `prefix_eq`), P1, P2, shape-dependent P3/P4, and P5. -/
structure ShapedIsMultiExtractableWith {Plain Stmt Z : Type}
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (F : ShapedVCFamily k X Y Msg Cm Shape) (rule : ShapedRule k Cm Plain Stmt Shape)
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (E : SharedVCOracle X Y) (ME : SharedMultiExtractor k Cm (ShapedDm F) E.S)
    (code : TpDCode k (ShapedDm F) Z) {Ω : Type*} (p : StdSimplex ℝ Ω)
    (Ref : Ω → QuantumRuntime (sharedMixedOracleSpec X Y)) (κ : MEErrors) : Prop where
  /-- Admissibility without `eq_bot_of_not_injective`: prefix consistency for all tuples. -/
  admissible : ME.Admissible
  /-- P1: simulation indistinguishability against `Ref`. -/
  sim : SharedSimulates.{v, w} p Ref E κ.sim
  /-- P2, first half: self-commutativity of the shared oracle. -/
  commute : SharedOraclesCommute E
  /-- P2, second half: commutation error bound for queries and classical reads. -/
  com : SharedComBound.{v, w} E ME code κ.com
  /-- P3: shape-dependent multi-extraction correctness over the shared oracle. -/
  extract : ShapedExtractionCorrect.{v, w} F E ME code κ.extract
  /-- P4: shape-dependent offline extractability over the shared oracle. -/
  offline : ShapedOfflineExtractable.{v, w} F rule ivAccept E ME code κ.offline
  /-- P5: online indistinguishability over the shared oracle. -/
  online : SharedOnlineIndistinguishable.{v, w} E ME code κ.online

theorem ShapedIsMultiExtractableWith.mono {Plain Stmt Z : Type} [Fintype Z] [DecidableEq Z]
    [AddGroup Z] {F : ShapedVCFamily k X Y Msg Cm Shape}
    {rule : ShapedRule k Cm Plain Stmt Shape}
    {ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool}
    {E : SharedVCOracle X Y} {ME : SharedMultiExtractor k Cm (ShapedDm F) E.S}
    {code : TpDCode k (ShapedDm F) Z} {Ω : Type*} {p : StdSimplex ℝ Ω}
    {Ref : Ω → QuantumRuntime (sharedMixedOracleSpec X Y)} {κ κ' : MEErrors}
    (h : ShapedIsMultiExtractableWith.{v, w} F rule ivAccept E ME code p Ref κ)
    (hκ : κ ≤ κ') :
    ShapedIsMultiExtractableWith.{v, w} F rule ivAccept E ME code p Ref κ' where
  admissible := h.admissible
  sim t A W x f ρ hx :=
    ⟨(h.sim t x f ρ hx).1.trans (add_le_add le_rfl (hκ.1 t)),
      (h.sim t x f ρ hx).2.trans (add_le_add le_rfl (hκ.1 t))⟩
  commute := h.commute
  com := ⟨fun t A Env α x ρ hx ↦ (h.com.1 t x ρ hx).trans (hκ.2.1 t),
    fun t A Env α x ρ c hx ↦ (h.com.2 t x ρ c hx).trans (hκ.2.1 t)⟩
  extract hk t n wVC wME A W x claim ρ hn hx h₁ h₂ :=
    (h.extract hk t n wVC wME x claim ρ hn hx h₁ h₂).trans (hκ.2.2.1 t wVC wME n)
  offline hk t qs wVC wME A W x claim ρ hx h₁ h₂ :=
    (h.offline hk t qs wVC wME x claim ρ hx h₁ h₂).trans (hκ.2.2.2.1 t wVC wME qs)
  online Yr Cell _ _ _ _ bot U hU t wVC wME wRec A W x f ρ hx h₁ h₂ h₃ := by
    have hle : κ.online t wVC wME wRec ^ (2⁻¹ : ℝ) ≤ κ'.online t wVC wME wRec ^ (2⁻¹ : ℝ) :=
      ENNReal.rpow_le_rpow (hκ.2.2.2.2 t wVC wME wRec) (by norm_num)
    obtain ⟨h₄, h₅⟩ := h.online Yr Cell bot U hU t wVC wME wRec x f ρ hx h₁ h₂ h₃
    exact ⟨h₄.trans (add_le_add le_rfl hle), h₅.trans (add_le_add le_rfl hle)⟩

end ShapedVC

end Quantum
