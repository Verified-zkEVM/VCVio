/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Unsalted.Defs
public import VCVio.Quantum.Oracle.Permutation.Commutator
public import VCVio.Quantum.VC.SharedOracle

/-!
# Shared-oracle Merkle multi-extractability in the permutation model (Q1b)

This module connects `UnsaltedMerkle` vector commitments directly to the two-sided compressed
permutation oracle `cpPermOracle (Rate × Cap)` over `qrpmSpec (Rate × Cap)` and the explicit
database extractor `permMerkleMultiExtract` reading `PermDatabase (Rate × Cap)`, formalizing open
lemma Q1(b) of Aria Naraghi's post-quantum soundness analysis for leanVM
(`https://ethresear.ch/t/26382`, §6; `https://github.com/aryaethn/leanvm-pq-soundness`, §7.5(b)):

* `PermMerkle.cmReadProjector`: Carolan–Majenz's assertion projectors `M_{x, a} = C_x Q_{x, a} C_x`
  (`arXiv:2609.28469`, Def. 3.5) on `PermDatabase S`.
* `PermMerkle.cmDigestReadProjector`: digest-projected assertion projectors `M_{x, d}^{dig}`
  producing a `Lossless` classical digest-read instrument `permReadStep` without collapsing intra-
  digest capacity bits.
* `PermMerkle.PermIsMultiExtractableWith`: direct two-sided QRPM multi-extractability predicate
  for `cpPermOracle S` (exposing both `.forward` and `.inverse` coherent ports) and
  `permMerkleMultiExtract`, omitting the random-oracle `SharedOraclesCommute` requirement (which
  fails for `C_x`) and requiring `PermComBound` across both `.forward` and `.inverse` queries.
* `PermMerkle.perm_merkle_multiExtractable_target`: **open target statement (left as `sorry`)**
  asserting `SimulatesQRPM` and `PermIsMultiExtractableWith` for `cpPermOracle (Rate × Cap)` and
  `permMerkleMultiExtract enc role d dig`.
-/

public section

open Matrix MeasureTheory OracleSpec Convexity
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace PermMerkle

open Quantum

/-! ## CM26 classical digest-read projectors on `PermDatabase S` -/

section Oracle

variable (S : Type) [Fintype S] [DecidableEq S]

/-- Basis projector on `PermDatabase S` testing whether `D.1 x = a`. -/
@[expose]
noncomputable def permReadProjector (x : S) (a : Option S) :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  diagonal fun D ↦ if D.1 x = a then 1 else 0

theorem permReadProjector_hermitian (x : S) (a : Option S) :
    (permReadProjector S x a)ᴴ = permReadProjector S x a := by
  ext D D'
  by_cases h : D = D'
  · subst h
    by_cases ha : D.1 x = a <;> simp [permReadProjector, conjTranspose_apply, ha]
  · simp [permReadProjector, conjTranspose_apply, h, Ne.symm h]

theorem permReadProjector_orthogonal (x : S) (a b : Option S) :
    permReadProjector S x a * permReadProjector S x b =
      if a = b then permReadProjector S x a else 0 := by
  rw [permReadProjector, permReadProjector, diagonal_mul_diagonal]
  ext D D'
  by_cases he : D = D' <;> by_cases hab : a = b <;>
    by_cases ha : D.1 x = a <;> by_cases hb : D.1 x = b <;>
    simp_all

theorem permReadProjector_complete (x : S) :
    ∑ a : Option S, permReadProjector S x a = 1 := by
  ext D D'
  by_cases he : D = D'
  · subst he; simp [permReadProjector, Matrix.sum_apply]
  · simp [permReadProjector, Matrix.sum_apply, he]

theorem permReadProjector_commute (x y : S) (a b : Option S) :
    permReadProjector S x a * permReadProjector S y b =
      permReadProjector S y b * permReadProjector S x a := by
  simp only [permReadProjector, diagonal_mul_diagonal, mul_comm]

/-- Carolan–Majenz assertion projector `M_{x, a} = C_x Q_{x, a} C_x` (`arXiv:2609.28469`,
Def. 3.5) on `PermDatabase S`. -/
@[expose]
noncomputable def cmReadProjector (x : S) (a : Option S) :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  compressPermAt S x * permReadProjector S x a * compressPermAt S x

theorem cmReadProjector_hermitian (x : S) (a : Option S) :
    (cmReadProjector S x a)ᴴ = cmReadProjector S x a := by
  simp only [cmReadProjector, conjTranspose_mul, conjTranspose_compressPermAt,
    permReadProjector_hermitian, Matrix.mul_assoc]

theorem cmReadProjector_orthogonal (x : S) (a b : Option S) :
    cmReadProjector S x a * cmReadProjector S x b =
      if a = b then cmReadProjector S x a else 0 := by
  calc cmReadProjector S x a * cmReadProjector S x b
      = compressPermAt S x * (permReadProjector S x a *
          ((compressPermAt S x * compressPermAt S x) * permReadProjector S x b)) *
          compressPermAt S x := by simp only [cmReadProjector, Matrix.mul_assoc]
    _ = compressPermAt S x * (permReadProjector S x a * permReadProjector S x b) *
          compressPermAt S x := by rw [compressPermAt_mul_self, Matrix.one_mul]
    _ = if a = b then cmReadProjector S x a else 0 := by
          rw [permReadProjector_orthogonal]
          split_ifs <;> simp [cmReadProjector]

theorem cmReadProjector_complete (x : S) :
    ∑ a : Option S, cmReadProjector S x a = 1 := by
  simp only [cmReadProjector, ← Finset.sum_mul, ← Finset.mul_sum, permReadProjector_complete,
    Matrix.mul_one, compressPermAt_mul_self]

/-- Digest-projected CM26 assertion projector `M_{x, d}^{dig} = C_x Q_{x, dig⁻¹(d)} C_x`. -/
@[expose]
noncomputable def cmDigestReadProjector {Digest : Type} [DecidableEq Digest]
    (dig : S → Digest) (x : S) (d : Option Digest) :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  compressPermAt S x * diagonal (fun D ↦ if (D.1 x).map dig = d then 1 else 0) *
    compressPermAt S x

theorem cmDigestReadProjector_hermitian {Digest : Type} [DecidableEq Digest]
    (dig : S → Digest) (x : S) (d : Option Digest) :
    (cmDigestReadProjector S dig x d)ᴴ = cmDigestReadProjector S dig x d := by
  have hdiag : (diagonal (fun D : PermDatabase S ↦ if (D.1 x).map dig = d then (1 : ℂ) else 0))ᴴ =
      diagonal (fun D ↦ if (D.1 x).map dig = d then (1 : ℂ) else 0) := by
    ext D D'
    by_cases h : D = D'
    · subst h
      by_cases hd : (D.1 x).map dig = d <;> simp [conjTranspose_apply, hd]
    · simp [conjTranspose_apply, h, Ne.symm h]
  simp only [cmDigestReadProjector, conjTranspose_mul, conjTranspose_compressPermAt, hdiag,
    Matrix.mul_assoc]

theorem cmDigestReadProjector_orthogonal {Digest : Type} [DecidableEq Digest]
    (dig : S → Digest) (x : S) (d₁ d₂ : Option Digest) :
    cmDigestReadProjector S dig x d₁ * cmDigestReadProjector S dig x d₂ =
      if d₁ = d₂ then cmDigestReadProjector S dig x d₁ else 0 := by
  have hdiag :
      diagonal (fun D : PermDatabase S ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0) *
        diagonal (fun D ↦ if (D.1 x).map dig = d₂ then (1 : ℂ) else 0) =
        if d₁ = d₂ then
          diagonal (fun D ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0)
        else 0 := by
    rw [diagonal_mul_diagonal]
    ext D D'
    by_cases he : D = D' <;> by_cases heq : d₁ = d₂ <;>
      by_cases h₁ : (D.1 x).map dig = d₁ <;> by_cases h₂ : (D.1 x).map dig = d₂ <;> simp_all
  calc cmDigestReadProjector S dig x d₁ * cmDigestReadProjector S dig x d₂
      = compressPermAt S x *
          (diagonal (fun D ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0) *
            ((compressPermAt S x * compressPermAt S x) *
              diagonal (fun D ↦ if (D.1 x).map dig = d₂ then (1 : ℂ) else 0))) *
          compressPermAt S x := by simp only [cmDigestReadProjector, Matrix.mul_assoc]
    _ = compressPermAt S x *
          (diagonal (fun D ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0) *
            diagonal (fun D ↦ if (D.1 x).map dig = d₂ then (1 : ℂ) else 0)) *
          compressPermAt S x := by rw [compressPermAt_mul_self, Matrix.one_mul]
    _ = if d₁ = d₂ then cmDigestReadProjector S dig x d₁ else 0 := by
          rw [hdiag]
          split_ifs <;> simp [cmDigestReadProjector]

theorem cmDigestReadProjector_complete {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) :
    ∑ d : Option Digest, cmDigestReadProjector S dig x d = 1 := by
  have hdiag : (∑ d : Option Digest, diagonal (fun D : PermDatabase S ↦
      if (D.1 x).map dig = d then (1 : ℂ) else 0)) = 1 := by
    ext D D'
    by_cases he : D = D'
    · subst he; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, he]
  simp only [cmDigestReadProjector, ← Finset.sum_mul, ← Finset.mul_sum, hdiag, Matrix.mul_one,
    compressPermAt_mul_self]

theorem cmDigestReadProjector_kraus_complete {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) :
    ∑ d : Option Digest,
      (cmDigestReadProjector S dig x d)ᴴ * cmDigestReadProjector S dig x d = 1 := by
  simp only [cmDigestReadProjector_hermitian, cmDigestReadProjector_orthogonal, ite_true]
  exact cmDigestReadProjector_complete S dig x

/-- Projective classical digest read on `PermDatabase S` as a `Lossless` `SubInstrument` on
`Unit × PermDatabase S`. -/
@[expose]
noncomputable def permReadStep {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) :
    SubInstrument (QReg.of Unit × QReg.of (PermDatabase S))
      (QReg.of Unit × QReg.of (PermDatabase S)) (Option Digest) :=
  (SubInstrument.ofKraus (cmDigestReadProjector S dig x)
    (cmDigestReadProjector_kraus_complete S dig x)).reindex
      (Equiv.uniqueProd (QReg.of (PermDatabase S)) Unit).symm
      (Equiv.uniqueProd (QReg.of (PermDatabase S)) Unit).symm

theorem lossless_permReadStep {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) : (permReadStep S dig x).Lossless := by
  have hl : (SubInstrument.ofKraus (cmDigestReadProjector S dig x)
      (cmDigestReadProjector_kraus_complete S dig x)).Lossless :=
    DSubInstrument.lossless_ofKraus _ _
  exact hl.reindex _ _

/-- Classical digest read against a fixed permutation `φ : Equiv.Perm S`. -/
@[expose]
noncomputable def permRomReadStep {Digest : Type} (dig : S → Digest) (φ : Equiv.Perm S) (x : S) :
    SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) (Option Digest) :=
  SubInstrument.pure (some (dig (φ x)))

end Oracle

/-! ## Permutation mixed / coherent extraction & recording runtimes -/

section PermRuntimes

variable (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- Mixed two-sided permutation + digest-read oracle signature. -/
abbrev permMixedOracleSpec (Digest : Type) :=
  withReadSpec (qrpmSpec S) S (Option Digest)

/-- Port input registers of `cpPermOracle^(Ext)`: `.inl .forward` and `.inl .inverse` on `S × S`,
and `.inr ()` on `SharedTpIC k Cm × Z`. -/
abbrev permExtIn (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] : PermutationPort ⊕ Unit → QReg :=
  Sum.elim (fun _ : PermutationPort ↦ QReg.of (S × S)) fun _ ↦ QReg.of (SharedTpIC k Cm × Z)

/-- Port input registers of `cpPermOracle^(Record)`. -/
abbrev permRecIn (k : ℕ) (Cm Z Yr : Type) [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] [Fintype Yr] [DecidableEq Yr] : (PermutationPort ⊕ Unit) ⊕ Unit → QReg :=
  Sum.elim (permExtIn S k Cm Z) fun _ ↦ QReg.of (SharedTpIC k Cm × Yr)

/-- Mixed ordinary/extraction calls (with both `.forward` and `.inverse`) and digest reads. -/
abbrev permMixedExtSpec (k : ℕ) (Cm Digest Z : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] :=
  withReadSpec (EmulatedOracle.cohSpec (permExtIn S k Cm Z)) S (Option Digest)

/-- Mixed ordinary/extraction/record calls and digest reads. -/
abbrev permMixedRecSpec (k : ℕ) (Cm Digest Z Yr : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] [Fintype Yr] [DecidableEq Yr] :=
  withReadSpec (EmulatedOracle.cohSpec (permRecIn S k Cm Z Yr)) S (Option Digest)

/-- Base compressed permutation runtime with CM26 classical digest reads. -/
@[expose, reducible]
noncomputable def permCpMixedRuntime {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) : QuantumRuntime (permMixedOracleSpec S Digest) :=
  (compressedPermRuntime S).extend (permReadStep S dig)

/-- Reference mixed runtime for a fixed permutation `φ : Equiv.Perm S`. -/
@[expose, reducible]
noncomputable def permRomMixedRuntime {Digest : Type} (dig : S → Digest) (φ : Equiv.Perm S) :
    QuantumRuntime (permMixedOracleSpec S Digest) :=
  (permutationRuntime φ).extend (permRomReadStep S dig φ)

section ExtAndRec

variable {k : ℕ} {Cm Digest Z : Type}
  [Fintype Cm] [DecidableEq Cm] [Fintype Digest] [DecidableEq Digest]
  [Fintype Z] [DecidableEq Z] [AddGroup Z] {Dm : Fin k → Type}
  (ME : SharedMultiExtractor k Cm Dm (PermDatabase S)) (code : TpDCode k Dm Z)

/-- Extend `cpPermOracle S` (retaining both `.forward` and `.inverse`) with `U_ME`. -/
@[expose]
noncomputable def permWithExtract :
    EmulatedOracle (PermutationPort ⊕ Unit) (permExtIn S k Cm Z) :=
  (cpPermOracle S).extend (fun _ ↦ sharedExtractUnitary ME code)
    fun _ ↦ sharedExtractUnitary_mem_unitaryGroup ME code

/-- Mixed runtime over `cpPermOracle S` with `.forward`/`.inverse`, `U_ME`, and digest reads. -/
@[expose, reducible]
noncomputable def permMixedExtractRuntime (dig : S → Digest) :
    QuantumRuntime (permMixedExtSpec S k Cm Digest Z) :=
  (permWithExtract S ME code).coherent.toRuntime.extend (permReadStep S dig)

variable {Yr Cell : Type} [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]

/-- Adjoin `SharedRecReg` initialized to `bot` onto `permWithExtract`. -/
@[expose, reducible]
noncomputable def permWithRecReg (bot : Cell) :
    EmulatedOracle (PermutationPort ⊕ Unit) (permExtIn S k Cm Z) :=
  (permWithExtract S ME code).addRegister (QReg.of (SharedRecReg k Cm Dm Cell))
    (SubState.basis (SharedRecReg.const bot))

/-- Permutation `Record(U)` over `cpPermOracle S` and `ME`. -/
@[expose]
noncomputable def permWithRecord (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    EmulatedOracle ((PermutationPort ⊕ Unit) ⊕ Unit) (permRecIn S k Cm Z Yr) :=
  (permWithRecReg S ME code bot).extend (fun _ ↦ sharedRecordUnitary U)
    fun _ ↦ sharedRecordUnitary_mem_unitaryGroup hU

/-- Permutation `Record(MultiExtract', U)` over `cpPermOracle S` and `ME`. -/
@[expose]
noncomputable def permWithRecordME (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    EmulatedOracle ((PermutationPort ⊕ Unit) ⊕ Unit) (permRecIn S k Cm Z Yr) :=
  (permWithRecReg S ME code bot).extend (fun _ ↦ sharedRecordMEUnitary ME U)
    fun _ ↦ sharedRecordMEUnitary_mem_unitaryGroup ME hU

/-- Frame a digest read past `SharedRecReg`. -/
@[expose]
noncomputable def permRecordingRead (dig : S → Digest) (x : S) :
    SubInstrument (QReg.of Unit × (QReg.of (PermDatabase S) × QReg.of (SharedRecReg k Cm Dm Cell)))
      (QReg.of Unit × (QReg.of (PermDatabase S) × QReg.of (SharedRecReg k Cm Dm Cell)))
      (Option Digest) :=
  ((permReadStep S dig x).frame (QReg.of (SharedRecReg k Cm Dm Cell))).reindex
    (Equiv.prodAssoc (QReg.of Unit) (QReg.of (PermDatabase S)) _)
    (Equiv.prodAssoc (QReg.of Unit) (QReg.of (PermDatabase S)) _)

/-- Recording runtime in `Record(U)` over `cpPermOracle S`. -/
@[expose, reducible]
noncomputable def permMixedRecordRuntime (dig : S → Digest) (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    QuantumRuntime (permMixedRecSpec S k Cm Digest Z Yr) :=
  (permWithRecord S ME code bot U hU).coherent.toRuntime.extend (permRecordingRead S dig)

/-- Recording runtime in `Record(MultiExtract', U)` over `cpPermOracle S`. -/
@[expose, reducible]
noncomputable def permMixedRecordMERuntime (dig : S → Digest) (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    QuantumRuntime (permMixedRecSpec S k Cm Digest Z Yr) :=
  (permWithRecordME S ME code bot U hU).coherent.toRuntime.extend (permRecordingRead S dig)

/-- Total ordinary permutation mass (`.forward` + `.inverse`) plus read trace in `Record(U)`. -/
@[expose]
noncomputable def permRecordVCWeight (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    ∀ p, Matrix ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S)
      ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S) ℂ → ℝ≥0∞ :=
  QuantumRuntime.withReadWeight fun _ σ ↦
    ENNReal.ofReal (MatrixMap.conj
      ((permWithRecord S ME code bot U hU).indexProj (.inl (.inl .forward))) σ).trace.re +
    ENNReal.ofReal (MatrixMap.conj
      ((permWithRecord S ME code bot U hU).indexProj (.inl (.inl .inverse))) σ).trace.re

/-- Extraction or recording index mass in `Record(U)`; reads contribute zero. -/
@[expose]
noncomputable def permRecordIndexWeight (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (i : (PermutationPort ⊕ Unit) ⊕ Unit) :
    ∀ p, Matrix ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S)
      ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S) ℂ → ℝ≥0∞
  | .inl _, σ => ENNReal.ofReal (MatrixMap.conj
      ((permWithRecord S ME code bot U hU).indexProj i) σ).trace.re
  | .inr _, _ => 0

end ExtAndRec

end PermRuntimes

/-! ## Classical digest checks and permutation challengers -/

section PermCalls

variable {S Digest : Type} {k : ℕ} {Cm Z : Type}
  [Fintype S] [DecidableEq S] [Fintype Digest] [DecidableEq Digest]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {Dm : Fin k → Type}

/-- Read a digest address `t : S` from the mixed permutation read port. -/
@[expose]
noncomputable def permCheckedRead (B : QReg) (t : S) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B (Option Digest) :=
  QuantumComp₂.bind (QComp.act (B := QReg.of (Unit × B))
    (SubInstrument.relabel (Equiv.uniqueProd B Unit).symm)) fun _ ↦
    QuantumComp₂.bind (QuantumComp₂.query (spec := permMixedExtSpec S k Cm Digest Z)
      (.inr t) B (Equiv.refl (Unit × B))) fun a ↦
      QuantumComp₂.bind (QComp.act (SubInstrument.relabel (Equiv.uniqueProd B Unit))) fun _ ↦
        QuantumComp₂.pure a

/-- Uniform coins plus digest-read calls over `S →ₒ Digest`. -/
@[expose]
noncomputable def permCheckedOracleImpl (B : QReg) :
    QueryImpl (unifSpec + (S →ₒ Digest))
      (OptionT (QComp (permMixedExtSpec S k Cm Digest Z) B B)) :=
  (⟨fun n ↦ OptionT.mk (some <$> QComp.coinImpl (permMixedExtSpec S k Cm Digest Z) B n)⟩ :
    QueryImpl unifSpec (OptionT (QComp (permMixedExtSpec S k Cm Digest Z) B B))) +
    (⟨fun t ↦ OptionT.mk (permCheckedRead B t)⟩ :
      QueryImpl (S →ₒ Digest) (OptionT (QComp (permMixedExtSpec S k Cm Digest Z) B B)))

/-- Run a classical verification algorithm against `permCheckedRead`. -/
@[expose]
noncomputable def permRunClassicalChecked {α : Type} (B : QReg)
    (p : OracleComp (unifSpec + (S →ₒ Digest)) α) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B (Option α) :=
  (simulateQ (permCheckedOracleImpl B) p).run

/-- Decoded output of a permutation extraction port reading. -/
@[expose]
noncomputable def permReadExtract (code : TpDCode k Dm Z) (tic : SharedTpIC k Cm) :
    (Σ i : PermutationPort ⊕ Unit, permExtIn S k Cm Z i) → Option (TpDLen k Dm tic.1)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr _, m⟩ => code.decodeAt tic.1 (m : SharedTpIC k Cm × Z).2

/-- Coherent extraction call on `⟨.inr (), (tic, 0)⟩`. -/
@[expose]
noncomputable def permExtractQuery [AddGroup Z] (code : TpDCode k Dm Z) (B : QReg)
    (tic : SharedTpIC k Cm) :
    QComp (EmulatedOracle.cohSpec (permExtIn S k Cm Z)) B B (Option (TpDLen k Dm tic.1)) :=
  QComp.callBasis (spec := EmulatedOracle.cohSpec (permExtIn S k Cm Z)) () B
    (⟨.inr (), ((tic, 0) : SharedTpIC k Cm × Z)⟩ :
      Σ i : PermutationPort ⊕ Unit, permExtIn S k Cm Z i)
    fun o _ ↦ permReadExtract code tic o

end PermCalls

section PermChallengers

variable {S Digest LeafRole Msg Cm Z : Type} {k : ℕ}
  [Fintype S] [DecidableEq S] [Fintype Digest] [DecidableEq Digest]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  {ℓ : Fin k → ℕ} {Td Pf : Fin k → Type}
  (VC : ∀ i, VectorCommitment S Digest Msg Cm (Td i) (Pf i) (ℓ i))

/-- Run `VC_i.Check` against `permCheckedRead`. -/
@[expose]
noncomputable def permCheckAt (B : QReg) (i : Fin k) (cm : Cm)
    (ans : PartialVec (ℓ i) Msg) (pf : Pf i) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool := do
  let result ← permRunClassicalChecked B ((VC i).check cm ans pf)
  pure (result.getD false)

/-- P3 challenger over `permMixedExtSpec`. -/
@[expose]
noncomputable def permExtractChallenger (code : TpDCode k (DmOf ℓ Msg Td) Z) (hk : 1 ≤ k)
    (n : ℕ) (c : SharedExtractClaim k Cm) (B : QReg) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  QuantumComp₂.bind (QuantumComp.liftOrdinary
    (permExtractQuery code B (SharedTpIC.full hk c.cm))) fun
    | none => QuantumComp₂.pure false
    | some tdm =>
      (QComp.pi fun i : Fin k ↦
        openAt VC B i (tdm i).1.dom (tdm i).2).bind fun pf ↦
        (QComp.allIn c.W fun i ↦
          permCheckAt VC B i (c.cm i) (tdm i).1 (pf i)).bind fun b ↦
          QuantumComp₂.pure (!b && decide (c.W.card ≤ n))

/-- Finishing step of the P4 challenger over `permMixedExtSpec`. -/
@[expose]
noncomputable def permOfflineFinish [DecidableEq Msg] [∀ i, DecidableEq (Pf i)]
    (hk : 1 ≤ k) (qs : ℕ) (c : SharedOpeningClaim k Cm Msg ℓ Pf) (B : QReg)
    (r : Bool × Option (TpDLen k (DmOf ℓ Msg Td) (TupleLen.full hk)) × Bool) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  match r.2.1 with
  | none => QuantumComp₂.pure false
  | some tdm => (QComp.pi fun i : Fin k ↦
      openAt VC B i (c.ans i).dom (tdm i).2).bind fun pf' ↦
        QuantumComp₂.pure (r.1 && r.2.2 &&
          decide (∃ i : Fin k, ¬ PartialVec.Agrees (tdm i).1 (c.ans i) ∨ pf' i ≠ c.pf i) &&
          decide (∑ i, (c.ans i).dom.card ≤ qs))

/-- P4 challenger over `permMixedExtSpec`. -/
@[expose]
noncomputable def permOfflineChallenger [DecidableEq Msg] [∀ i, DecidableEq (Pf i)]
    (code : TpDCode k (DmOf ℓ Msg Td) Z) (hk : 1 ≤ k) (qs : ℕ)
    (c : SharedOpeningClaim k Cm Msg ℓ Pf) (B : QReg) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  (QComp.allIn c.W fun i ↦ permCheckAt VC B i (c.cm i) (c.ans i) (c.pf i)).bind fun b₁ ↦
    QuantumComp₂.bind (QuantumComp.liftOrdinary
      (permExtractQuery code B (SharedTpIC.full hk c.cm))) fun otdm ↦
      (QComp.allIn c.Wᶜ fun i ↦
        permCheckAt VC B i (c.cm i) (c.ans i) (c.pf i)).bind fun b₂ ↦
        permOfflineFinish VC (Z := Z) hk qs c B (b₁, otdm, b₂)

end PermChallengers

/-! ## Permutation-database Merkle extractor and properties P1–P5 -/

section PermME

variable {S Digest LeafRole Msg : Type} {k : ℕ}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Digest] [LinearOrder Digest] [DecidableEq Digest]
  [Fintype Msg] [LinearOrder Msg]

/-- View a partial permutation database `D : PermDatabase S` as a partial digest table
`S → Option Digest` through `dig : S → Digest`. -/
@[expose]
def digestTable (dig : S → Digest) (D : PermDatabase S) : S → Option Digest :=
  fun x ↦ (D.apply x).map dig

/-- Shared-database unsalted Merkle extractor reading directly from `PermDatabase S` via `dig`. -/
@[expose]
def permMerkleMultiExtract
    (enc : MerkleTreeHashing.QueryEncoding S LeafRole Unit Msg Digest)
    (role : Fin k → LeafRole) (d : Fin k → ℕ) (dig : S → Digest) :
    SharedMultiExtractor k Digest
      (DmOf (fun i ↦ 2 ^ d i) Msg (fun i ↦ UnsaltedMerkle.Td Digest (d i)))
      (PermDatabase S) where
  extract tic D i :=
    let j : Fin k := Fin.castLE tic.1.len_le i
    UnsaltedMerkle.extract enc (role j) (d j) (tic.2 i) (digestTable dig D)

omit [Fintype S] [DecidableEq S] [AddCommGroup S] [DecidableEq Digest] in
/-- The permutation-database Merkle multi-extractor satisfies `SharedMultiExtractor.Admissible`. -/
theorem permMerkleMultiExtract_admissible
    (enc : MerkleTreeHashing.QueryEncoding S LeafRole Unit Msg Digest)
    (role : Fin k → LeafRole) (d : Fin k → ℕ) (dig : S → Digest) :
    (permMerkleMultiExtract enc role d dig).Admissible where
  prefix_eq _ _ _ _ _ := rfl

end PermME

/-- Output register for permutation P2 query commutation. -/
abbrev PermComOut (S : Type) (k : ℕ) (Cm Z : Type) [Fintype S] [DecidableEq S]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] (Env : QReg) : QReg :=
  QReg.of (((S × S) × (SharedTpIC k Cm × Z)) × Env)

/-- Output register for permutation P2 digest-read commutation. -/
abbrev PermReadComOut (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] (Env : QReg) : QReg :=
  QReg.of ((SharedTpIC k Cm × Z) × Env)

section PermProperties

variable (S : Type) {k : ℕ} {Digest Msg Z : Type}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Digest] [DecidableEq Digest]
  [Fintype Z] [DecidableEq Z] [AddGroup Z]

/-- **Perm P1**: two-sided `cpPermOracle` with CM26 digest reads simulates the uniform random
permutation mixed runtime within `κsim t`. -/
@[expose]
def PermMixedSimulates (dig : S → Digest) (κsim : ℕ → ℝ≥0∞) : Prop :=
  SimulatesQRPM.{v, w} S (compressedPermRuntime S) κsim ∧
  ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (permMixedOracleSpec S Digest) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A), x.IsTotalQueryBound t →
    (permCpMixedRuntime S dig).evalDistMap .instruments x ρ f {true} ≤
        mixedLawWith (StdSimplex.barycenter : StdSimplex ℝ (Equiv.Perm S))
          (fun φ ↦ permRomMixedRuntime S dig φ) .instruments x ρ (fun _ ↦ f) {true} + κsim t ∧
      mixedLawWith (StdSimplex.barycenter : StdSimplex ℝ (Equiv.Perm S))
          (fun φ ↦ permRomMixedRuntime S dig φ) .instruments x ρ (fun _ ↦ f) {true} ≤
        (permCpMixedRuntime S dig).evalDistMap .instruments x ρ f {true} + κsim t

variable {Cm : Type} [Fintype Cm] [DecidableEq Cm] {Dm : Fin k → Type}
  (ME : SharedMultiExtractor k Cm Dm (PermDatabase S)) (code : TpDCode k Dm Z)

/-- Commutation defect `U_ME cpO_p − cpO_p U_ME` for `p ∈ {.forward, .inverse}`. -/
@[expose]
noncomputable def permComDefect (p : PermutationPort) (Env : QReg) :
    Matrix (PermComOut S k Cm Z Env × QReg.of (PermDatabase S))
      (PermComOut S k Cm Z Env × QReg.of (PermDatabase S)) ℂ :=
  onFactor (slotSnd₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      (sharedExtractUnitary ME code) *
    onFactor (slotFst₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      ((cpPermOracle S).U p) -
  onFactor (slotFst₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      ((cpPermOracle S).U p) *
    onFactor (slotSnd₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      (sharedExtractUnitary ME code)

/-- Squared query commutation defect in `permMixedExtractRuntime` for port `p`. -/
@[expose]
noncomputable def permComError (dig : S → Digest) (p : PermutationPort) {A Env : QReg}
    {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermComOut S k Cm Z Env) α) (ρ : SubState A) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (permComDefect S ME code p Env *
    (show Matrix (PermComOut S k Cm Z Env × QReg.of (PermDatabase S))
        (PermComOut S k Cm Z Env × QReg.of (PermDatabase S)) ℂ from
      ((permMixedExtractRuntime S ME code dig).jointPost₂ .instruments x ρ a).matrix) *
    (permComDefect S ME code p Env)ᴴ).trace.re

/-- Digest-read / extraction defect `J U_ME − U_ME J` using `cmDigestReadProjector`. -/
@[expose]
noncomputable def permReadComDefect (dig : S → Digest) (Env : QReg) (c : S)
    (d : Option Digest) :
    Matrix (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S))
      (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S)) ℂ :=
  let U := onFactor (slotFst (SharedTpIC k Cm × Z) Env (PermDatabase S))
    (sharedExtractUnitary ME code)
  let J := (1 : Matrix (PermReadComOut k Cm Z Env) (PermReadComOut k Cm Z Env) ℂ) ⊗ₖ
    cmDigestReadProjector S dig c d
  J * U - U * J

/-- Squared digest-read / extraction commutation error. -/
@[expose]
noncomputable def permReadComError (dig : S → Digest) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → S) : ℝ≥0∞ :=
  ∑' l, ∑ d, ENNReal.ofReal (permReadComDefect S ME code dig Env (c l) d *
    (show Matrix (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S))
        (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S)) ℂ from
      ((permMixedExtractRuntime S ME code dig).jointPost₂ .instruments x ρ l).matrix) *
    (permReadComDefect S ME code dig Env (c l) d)ᴴ).trace.re

/-- **Perm P2**: commutation bound for `U_ME` against both `.forward` and `.inverse` of
`cpPermOracle S` and against CM26 classical digest reads. -/
@[expose]
def PermComBound (dig : S → Digest) (κcom : ℕ → ℝ≥0∞) : Prop :=
  (∀ (p : PermutationPort) (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermComOut S k Cm Z Env) α) (ρ : SubState A),
    x.IsTotalQueryBound t → permComError S ME code dig p x ρ ≤ κcom t) ∧
  (∀ (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → S),
    x.IsTotalQueryBound t → permReadComError S ME code dig x ρ c ≤ κcom t)

variable {ℓ : Fin k → ℕ} {Td Pf : Fin k → Type}
  (VC : ∀ i, VectorCommitment S Digest Msg Digest (Td i) (Pf i) (ℓ i))

/-- **Perm P3**: multi-extraction correctness over `cpPermOracle S` (adversary with `.forward`,
`.inverse`, and extraction; verifier checking via `permCheckedRead`). -/
@[expose]
def PermExtractionCorrect (dig : S → Digest)
    (ME : SharedMultiExtractor k Digest (DmOf ℓ Msg Td) (PermDatabase S))
    (code : TpDCode k (DmOf ℓ Msg Td) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t n : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (permExtIn S k Digest Z)) W A)
    (claim : ∀ u, W u → SharedExtractClaim k Digest) (ρ : SubState A),
    n ≤ k → x.IsQueryBound (fun _ ↦ t) →
    (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .forward) +
      (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .inverse) ≤ wVC →
    (permWithExtract S ME code).totalMass .instruments x
      (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inr ()) ≤ wME →
    (permMixedExtractRuntime S ME code dig).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        permExtractChallenger VC code hk n (claim u y) u) ρ Sigma.snd {true} ≤ κ t wVC wME n

/-- **Perm P4**: offline extractability over `cpPermOracle S`. -/
@[expose]
def PermOfflineExtractable [DecidableEq Msg] [∀ i, DecidableEq (Pf i)] (dig : S → Digest)
    (ME : SharedMultiExtractor k Digest (DmOf ℓ Msg Td) (PermDatabase S))
    (code : TpDCode k (DmOf ℓ Msg Td) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t qs : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (permExtIn S k Digest Z)) W A)
    (claim : ∀ u, W u → SharedOpeningClaim k Digest Msg ℓ Pf) (ρ : SubState A),
    x.IsQueryBound (fun _ ↦ t) →
    (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .forward) +
      (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .inverse) ≤ wVC →
    (permWithExtract S ME code).totalMass .instruments x
      (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inr ()) ≤ wME →
    (permMixedExtractRuntime S ME code dig).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        permOfflineChallenger VC code hk qs (claim u y) u) ρ Sigma.snd {true} ≤
      κ t wVC wME qs

/-- **Perm P5**: online indistinguishability over `cpPermOracle S` with `.forward`, `.inverse`,
reads, extraction, and recording. -/
@[expose]
def PermOnlineIndistinguishable [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
    (dig : S → Digest) (ME : SharedMultiExtractor k Digest Dm (PermDatabase S))
    (code : TpDCode k Dm Z) (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ (Yr Cell : Type) [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell] (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (t : ℕ) (wVC wME wRec : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (permMixedRecSpec S k Digest Digest Z Yr) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A),
    x.IsTotalQueryBound t →
    (permMixedRecordRuntime S ME code dig bot U hU).totalWeight .instruments
      (permRecordVCWeight S ME code bot U hU) x
      (ρ.matrix ⊗ₖ (permWithRecord S ME code bot U hU).init.matrix) ≤ wVC →
    (permMixedRecordRuntime S ME code dig bot U hU).totalWeight .instruments
      (permRecordIndexWeight S ME code bot U hU (.inl (.inr ()))) x
      (ρ.matrix ⊗ₖ (permWithRecord S ME code bot U hU).init.matrix) ≤ wME →
    (permMixedRecordRuntime S ME code dig bot U hU).totalWeight .instruments
      (permRecordIndexWeight S ME code bot U hU (.inr ())) x
      (ρ.matrix ⊗ₖ (permWithRecord S ME code bot U hU).init.matrix) ≤ wRec →
    (permMixedRecordRuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) ≤
      (permMixedRecordMERuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) + κ t wVC wME wRec ^ (2⁻¹ : ℝ) ∧
    (permMixedRecordMERuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) ≤
      (permMixedRecordRuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) + κ t wVC wME wRec ^ (2⁻¹ : ℝ)

variable [Fintype Msg] [DecidableEq Msg] [∀ i, Fintype (Td i)] [∀ i, DecidableEq (Td i)]
  [∀ i, DecidableEq (Pf i)]

/-- Two-sided QRPM multi-extractability directly over `cpPermOracle S` and `ME`, bundling P1–P5
without assuming `OraclesCommute`. -/
structure PermIsMultiExtractableWith (dig : S → Digest)
    (ME : SharedMultiExtractor k Digest (DmOf ℓ Msg Td) (PermDatabase S))
    (code : TpDCode k (DmOf ℓ Msg Td) Z) (κ : MEErrors) : Prop where
  /-- Admissibility without `eq_bot_of_not_injective`. -/
  admissible : ME.Admissible
  /-- P1: two-sided QRPM simulation with CM26 digest reads. -/
  sim : PermMixedSimulates.{v, w} S dig κ.sim
  /-- P2: commutation bound against `.forward`, `.inverse`, and CM26 digest reads. -/
  com : PermComBound.{v, w} S ME code dig κ.com
  /-- P3: multi-extraction correctness over `cpPermOracle S`. -/
  extract : PermExtractionCorrect.{v, w} S VC dig ME code κ.extract
  /-- P4: offline extractability over `cpPermOracle S`. -/
  offline : PermOfflineExtractable.{v, w} S VC dig ME code κ.offline
  /-- P5: online indistinguishability over `cpPermOracle S`. -/
  online : PermOnlineIndistinguishable.{v, w} S dig ME code κ.online

end PermProperties

/-! ## Open target statement (Q1b): online Merkle multi-extractability in QRPM -/

section TargetQ1b

/-- **Permuted-digest Merkle error bundle** parameterized by universal constants `c₁..c₄` and
capacity term `cCap`, matching `leanvm-pq-soundness` §7.5(b). -/
@[expose]
noncomputable def permMerkleErrors (NS Ncap Ndig dmax : ℕ) (c₁ c₂ c₃ c₄ cCap : ℝ) : MEErrors where
  sim := fun t ↦ min 1 (cm26SimError NS (2 * t) + ENNReal.ofReal cCap * (t ^ 3 : ℕ) / Ncap)
  com := fun t ↦ min 4 (ENNReal.ofReal c₄ * (t : ℝ≥0∞) / Ndig)
  extract := fun _ _ _ n ↦ min 1 (ENNReal.ofReal c₁ * (n * 2 ^ dmax : ℕ) / Ndig)
  offline := fun t wVC _ qs ↦
    min 1 (ENNReal.ofReal c₃ * wVC * (t ^ 2 : ℕ) / Ndig +
      ENNReal.ofReal c₂ * (qs * (dmax + 1) : ℕ) / Ndig)
  online := fun t wVC _ _ ↦ min 1 (ENNReal.ofReal c₃ * wVC * (t ^ 2 : ℕ) / Ndig)

/-- Lift a permutation `φ : Equiv.Perm S` and digest map `dig : S → Digest` into the hash
function `fun x ↦ dig (φ x)`. -/
@[expose]
def permHashFun {S Digest : Type} (dig : S → Digest) (φ : Equiv.Perm S) : S → Digest :=
  fun x ↦ dig (φ x)

open scoped Classical in
/-- **Target (Q1b, QRPM online multi-extraction directly over `cpPermOracle` and
`permMerkleMultiExtract`)**:

For universal constants `c₁, c₂, c₃, c₄, cCap > 0`, for any finite group `S = Rate × Cap` with
regular digest projection `dig : S → Digest` (`|S| = Ndig * Ncap`) and shared-node unsalted
Merkle encoding `enc`, the two-sided compressed permutation oracle `cpPermOracle (Rate × Cap)`
and database extractor `permMerkleMultiExtract enc role d dig` directly satisfy
`PermIsMultiExtractableWith` with bounds `permMerkleErrors` (`leanvm-pq-soundness` §7.5(b)). -/
theorem perm_merkle_multiExtractable_target :
    ∃ c₁ c₂ c₃ c₄ cCap : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < cCap ∧
      ∀ (Rate Cap Digest LeafRole Msg Z : Type)
        [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
        [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
        [Fintype Digest] [LinearOrder Digest] [AddCommGroup Digest]
        [Fintype Msg] [LinearOrder Msg] [DecidableEq Msg]
        [Fintype Z] [DecidableEq Z] [AddGroup Z]
        {k dmax : ℕ}
        (dig : Rate × Cap → Digest)
        (_hreg : ∀ d : Digest, (Finset.univ.filter fun s ↦ dig s = d).card =
          Fintype.card (Rate × Cap) / Fintype.card Digest)
        (enc : MerkleTreeHashing.QueryEncoding (Rate × Cap) LeafRole Unit Msg Digest)
        (role : Fin k → LeafRole) (d : Fin k → ℕ)
        (_hd : ∀ i, d i ≤ dmax)
        (code : TpDCode k
          (DmOf (fun i ↦ 2 ^ d i) Msg (fun i ↦ UnsaltedMerkle.Td Digest (d i))) Z),
        PermIsMultiExtractableWith.{v, w} (Rate × Cap)
          (fun i ↦ (UnsaltedMerkle.scheme (Msg := Msg) enc (role i) (d i)).toVectorCommitment)
          dig (permMerkleMultiExtract enc role d dig) code
          (permMerkleErrors (Fintype.card (Rate × Cap)) (Fintype.card Cap)
            (Fintype.card Digest) dmax c₁ c₂ c₃ c₄ cCap) := by
  sorry

end TargetQ1b

end PermMerkle
